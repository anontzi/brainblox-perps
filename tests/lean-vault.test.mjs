import { test, before } from 'node:test'
import { existsSync } from 'node:fs'
import assert from 'node:assert/strict'
import { LiteSVM, FailedTransactionMetadata } from 'litesvm'
import { address, generateKeyPairSigner, createTransactionMessage, setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash,
  setTransactionMessageConfig, appendTransactionMessageInstructions, signTransactionMessageWithSigners, pipe, lamports, AccountRole, getAddressEncoder } from '@solana/kit'
import { ml_dsa44 } from '@noble/post-quantum/ml-dsa.js'
import { shake256 } from '@noble/hashes/sha3.js'

const SO = new URL('../lean/build/leanvault.so', import.meta.url).pathname
const skip = !existsSync(SO) && 'run lean/build.sh first'
const SIZE = 36456, SYSTEM = address('11111111111111111111111111111111')
const enc = getAddressEncoder(), SOL = 1_000_000_000n
let svm, program, payer, owner, vault, mldsa
const u64 = v => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(v), true); return b }
const cat = (...p) => Uint8Array.from(p.flatMap(x => [...x]))
const signer = (s, writable = false) => ({ address: s.address, role: writable ? AccountRole.WRITABLE_SIGNER : AccountRole.READONLY_SIGNER, signer: s })
const w = a => ({ address: a, role: AccountRole.WRITABLE })

async function send(ixs, feePayer = payer) {
  const tx = await signTransactionMessageWithSigners(pipe(
    createTransactionMessage({ version: 1 }),
    m => setTransactionMessageFeePayerSigner(feePayer, m),
    m => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m),
    m => setTransactionMessageConfig({ computeUnitLimit: 1_400_000, loadedAccountsDataSizeLimit: 4_000_000 }, m),
    m => appendTransactionMessageInstructions(ixs, m)))
  const res = svm.sendTransaction(tx)
  svm.expireBlockhash()
  if (res instanceof FailedTransactionMetadata) return { ok: false, err: String(res.err()), logs: res.meta().logs().join('\n') }
  return { ok: true, cu: Number(res.computeUnitsConsumed()) }
}
const data = () => Uint8Array.from(svm.getAccount(vault.address).data)
const read = off => new DataView(data().buffer).getBigUint64(off, true)
const bal = a => svm.getBalance(a) ?? 0n

function create(v) {
  const d = new Uint8Array(52); new DataView(d.buffer).setUint32(0, 0, true)
  d.set(u64(SOL), 4); d.set(u64(SIZE), 12); d.set(enc.encode(program), 20)
  return { programAddress: SYSTEM, data: d, accounts: [signer(payer, true), signer(v, true)] }
}
const init = (v, o, pk) => ({ programAddress: program, data: cat(u64(1), pk), accounts: [signer(v, true), signer(o)] })
const prepare = v => ({ programAddress: program, data: new Uint8Array(0), accounts: [w(v.address)] })

/** The bytes ML-DSA signs, hashed as the program does it. */
function order({ expiry, amount, dest, nonce = read(48), v = vault.address }) {
  return shake256(cat(new TextEncoder().encode('bxvault1'), u64(1), enc.encode(v), u64(nonce), u64(expiry), enc.encode(dest), u64(amount)), { dkLen: 32 })
}
function withdraw({ dest, amount, expiry = 1000n, sig, by = owner, key = mldsa, signed = {}, ownerSigns = true }) {
  sig ??= ml_dsa44.sign(order({ expiry, amount, dest, ...signed }), key.secretKey)
  const o = ownerSigns ? signer(by) : { address: by.address, role: AccountRole.READONLY }
  return { programAddress: program, data: cat(u64(expiry), u64(amount), sig), accounts: [w(vault.address), o, w(dest)] }
}
async function refused(ix, why, feePayer) {
  const before = [bal(vault.address), read(48)]
  const r = await send([ix], feePayer)
  assert.equal(r.ok, false, why + ' was accepted')
  assert.deepEqual([bal(vault.address), read(48)], before, why + ' changed the vault')
}

before(async () => {
  if (skip) return
  svm = new LiteSVM()
  program = (await generateKeyPairSigner()).address
  svm.addProgramFromFile(program, SO)
  payer = await generateKeyPairSigner(); owner = await generateKeyPairSigner(); vault = await generateKeyPairSigner()
  svm.airdrop(payer.address, lamports(100n * SOL)); svm.airdrop(owner.address, lamports(SOL))
  mldsa = ml_dsa44.keygen(new Uint8Array(32).fill(7))
  svm.warpToSlot(10n)
})

test('create, then prepare the key on chain', { skip }, async () => {
  const r = await send([create(vault), init(vault, owner, mldsa.publicKey)])
  assert.ok(r.ok, r.err + r.logs)
  const cus = []
  for (let step = 0; step < 22; step++) {
    const p = await send([prepare(vault)])
    assert.ok(p.ok, `step ${step}: ${p.err}\n${p.logs}`)
    cus.push(p.cu)
    if (step === 3) await refused(withdraw({ dest: payer.address, amount: 1n }), 'a half-prepared key')
  }
  console.log('prepare CU per step:', cus.join(' '))
  assert.equal(read(56), 22n)
  assert.equal((await send([prepare(vault)])).ok, false, 'a 23rd step')
})

test('both signatures move the funds', { skip }, async () => {
  const dest = (await generateKeyPairSigner()).address
  const r = await send([withdraw({ dest, amount: SOL / 10n })])
  assert.ok(r.ok, r.err + r.logs)
  assert.equal(bal(dest), SOL / 10n)
  console.log('withdraw CU:', r.cu)
  const back = bal(owner.address)
  const o = await send([withdraw({ dest: owner.address, amount: SOL / 10n })])
  assert.ok(o.ok, "to the owner's own wallet: " + o.err + o.logs)
  assert.equal(bal(owner.address) - back, SOL / 10n)
})

test('anything less is refused', { skip }, async () => {
  const dest = (await generateKeyPairSigner()).address, other = (await generateKeyPairSigner()).address
  const thief = await generateKeyPairSigner(); svm.airdrop(thief.address, lamports(SOL))
  const amount = SOL / 10n, evil = ml_dsa44.keygen(new Uint8Array(32).fill(9))
  await refused(withdraw({ dest, amount, ownerSigns: false }), 'no wallet signature')
  await refused(withdraw({ dest, amount, by: thief }), 'another wallet')
  await refused(withdraw({ dest, amount, sig: new Uint8Array(2420) }), 'no ML-DSA signature')
  await refused(withdraw({ dest, amount, key: evil }), 'another ML-DSA key')
  await refused(withdraw({ dest, amount, signed: { amount: 1n } }), 'a changed amount')
  await refused(withdraw({ dest, amount, signed: { dest: other } }), 'a changed destination')
  await refused(withdraw({ dest, amount, signed: { expiry: 999n } }), 'a changed expiry')
  await refused(withdraw({ dest, amount, signed: { v: other } }), "another vault's order")
  await refused(withdraw({ dest, amount, expiry: 9n }), 'an expired order')
  await refused(withdraw({ dest, amount: 1000n * SOL }), 'more than it holds')
  await refused(withdraw({ dest: vault.address, amount }), 'the vault as destination')
  const nonce = read(48), sig = ml_dsa44.sign(order({ expiry: 1000n, amount, dest }), mldsa.secretKey)
  assert.ok((await send([withdraw({ dest, amount, sig })])).ok)
  await refused(withdraw({ dest, amount, sig }), 'a replay')
  assert.equal(read(48), nonce + 1n)
})

test('nobody can take the vault over', { skip }, async () => {
  const thief = await generateKeyPairSigner(); svm.airdrop(thief.address, lamports(SOL))
  const evil = ml_dsa44.keygen(new Uint8Array(32).fill(9))
  await refused(init(vault, thief, evil.publicKey), 'initializing again')
  const fresh = await generateKeyPairSigner()
  assert.ok((await send([create(fresh)])).ok)
  const ix = init(fresh, thief, evil.publicKey)
  ix.accounts[0] = w(fresh.address)
  assert.equal((await send([ix])).ok, false, "initializing someone's account without its signature")
})
