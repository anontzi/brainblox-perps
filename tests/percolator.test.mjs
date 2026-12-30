// The v3 vault trading perps on Percolator in LiteSVM: its own program, unchanged, with the vault as the trader.
// Needs tests/percolator/percolator.so (compiled from aeyakovenko/percolator-lean, see README.md)
// and lean/build/guard.so (./lean/build.sh).
import { test, before } from 'node:test'
import assert from 'node:assert/strict'
import { existsSync } from 'node:fs'
import { LiteSVM, FailedTransactionMetadata } from 'litesvm'
import {
  generateKeyPairSigner, createTransactionMessage, setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash,
  setTransactionMessageConfig, appendTransactionMessageInstructions, signTransactionMessageWithSigners, pipe, lamports,
  getAddressEncoder, getBase64EncodedWireTransaction, getProgramDerivedAddress, AccountRole,
} from '@solana/kit'
import * as v3 from '../sdk/index.mjs'

const SO = new URL('../program/target/deploy/bloxvault_v3.so', import.meta.url).pathname
const PERC = new URL('./percolator/percolator.so', import.meta.url).pathname
const GUARD = new URL('../lean/build/guard.so', import.meta.url).pathname
const skip = existsSync(PERC) && existsSync(GUARD) ? false : 'percolator.so or guard.so is not there yet'
const TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA'
const enc = getAddressEncoder()
let guard, svm, program, payer, executor, mldsa, wallet, vault, lastSize

async function send(signer, ixs) {
  const msg = pipe(
    createTransactionMessage({ version: 1 }),
    m => setTransactionMessageFeePayerSigner(signer, m),
    m => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m),
    m => setTransactionMessageConfig({ computeUnitLimit: 1_400_000, loadedAccountsDataSizeLimit: 4_000_000 }, m),
    m => appendTransactionMessageInstructions(ixs, m),
  )
  const tx = await signTransactionMessageWithSigners(msg)
  lastSize = Buffer.from(getBase64EncodedWireTransaction(tx), 'base64').length
  const res = svm.sendTransaction(tx)
  svm.expireBlockhash()
  if (res instanceof FailedTransactionMetadata) {
    const logs = res.meta().logs().join('\n')
    const m = logs.match(/Program (\S+) failed: custom program error: 0x([0-9a-f]+)/)
    return { ok: false, code: m && m[1] === program ? parseInt(m[2], 16) : null, err: String(res.err()), logs }
  }
  return { ok: true, cu: res.computeUnitsConsumed(), logs: res.logs().join('\n') }
}

// Record sizes, from percolator-cli src/next/records.ts
const DEX_SIZE = 80, MARKET_SIZE = 456, LEG = 96, PORTFOLIO_SIZE = 136 + 8 * LEG
const COIN = 1_000_000n, USD = 1_000_000n, PRICE = 1000n * USD
let perc, dex, dexVault, market, oracle, mint, vaultUsdc, other, otherUsdc, mine, theirs

const bytes = (op, ...values) => {
  const out = [Uint8Array.of(op)]
  for (const x of values) {
    if (typeof x === 'bigint') { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, x, true); out.push(b) }
    else if (typeof x === 'number') out.push(Uint8Array.of(x))
    else out.push(x)
  }
  return Uint8Array.from(out.flatMap(p => [...p]))
}
const r = address => ({ address })
const w = address => ({ address, writable: true })
const s = (k, writable = false) => ({ address: k.address, signer: true, writable, keypair: k })
const action = (data, accounts) => ({ program: perc, data, accounts })
/** A plain instruction, not through the vault. */
const plain = a => ({ programAddress: a.program, data: a.data, accounts: a.accounts.map(x => ({
  address: x.address,
  role: x.signer ? (x.writable ? AccountRole.WRITABLE_SIGNER : AccountRole.READONLY_SIGNER) : (x.writable ? AccountRole.WRITABLE : AccountRole.READONLY),
  ...(x.keypair ? { signer: x.keypair } : {}),
})) })
const must = async list => { const res = await send(payer, list); assert.ok(res.ok, res.err + '\n' + res.logs); return res }

const account = (address, owner, data) => svm.setAccount({ address, data, executable: false, lamports: lamports(100_000_000n), programAddress: owner, space: BigInt(data.length) })
function tokenAccount(owner, amount) {
  const d = new Uint8Array(165)
  d.set(enc.encode(mint), 0); d.set(enc.encode(owner), 32)
  new DataView(d.buffer).setBigUint64(64, amount, true)
  d[108] = 1
  return d
}
const u64 = (key, at) => new DataView(Uint8Array.from(svm.getAccount(key).data).buffer).getBigUint64(at, true)
/** The position in the one market: { side, contracts } or null. */
function position(portfolio) {
  const d = Uint8Array.from(svm.getAccount(portfolio).data)
  for (let i = 0; i < 8; i++) if (d[136 + i * LEG] === 1) return { side: d[136 + i * LEG + 1], contracts: u64(portfolio, 136 + i * LEG + 48) }
  return null
}
const fresh = async size => { const k = await generateKeyPairSigner(); account(k.address, perc, new Uint8Array(size)); return k }

/** The owner signs one instruction with both keys and a relayer brings it. */
async function own(name, a, { ml = mldsa } = {}) {
  const o = v3.encodeOrder({ network: v3.NETWORK.devnet, program, vault, number: v3.nextNumber(svm.getAccount(vault).data),
    expires: svm.getClock().unixTimestamp + 600n, action: a })
  const res = await send(executor, [
    v3.ed25519Ix({ walletPublicKey: wallet.publicKey, walletSignature: v3.signWallet(o, wallet.secret), message: v3.walletMessage(o) }),
    v3.actIx({ program, executor, vault, order: o, signature: v3.signOrder(o, ml.secretKey), action: a }),
  ])
  if (res.ok) console.log(`  ${name}: ${res.cu} compute units, ${lastSize} bytes`)
  return res
}
const ok = async (name, a) => { const res = await own(name, a); assert.ok(res.ok, res.err + '\n' + res.logs) }

const open = () => action(bytes(5), [r(dex), s(mine, true), { address: vault, signer: true }])
const deposit = amount => action(bytes(6, amount), [r(dex), w(mine.address), { address: vault, signer: true }, w(vaultUsdc), r(mint), w(dexVault), r(TOKEN)])
const withdraw = (amount, markets) => action(bytes(7, amount), [r(dex), w(mine.address), { address: vault, signer: true }, w(vaultUsdc), r(mint), w(dexVault), r(TOKEN), ...markets.map(r)])
/** Op 11: the first portfolio buys, the second sells; price 0 is the mark. */
const trade = (buyer, seller, contracts) => action(bytes(11, 0, 0, contracts, 0n), [r(dex), w(buyer.p), w(seller.p), buyer.who, seller.who, w(market.address)])

before(async () => {
  if (skip) return
  svm = new LiteSVM()
  program = (await generateKeyPairSigner()).address
  perc = (await generateKeyPairSigner()).address
  svm.addProgramFromFile(program, SO)
  svm.addProgramFromFile(perc, PERC)
  guard = (await generateKeyPairSigner()).address
  svm.addProgramFromFile(guard, GUARD)
  ;[payer, executor, oracle, other] = await Promise.all([1, 2, 3, 4].map(() => generateKeyPairSigner()))
  for (const k of [payer, executor]) svm.airdrop(k.address, lamports(20_000_000_000n))
  mint = (await generateKeyPairSigner()).address
  const m = new Uint8Array(82); m[44] = 6; m[45] = 1
  account(mint, TOKEN, m)

  const d = await fresh(DEX_SIZE)
  dex = d.address
  ;[dexVault] = await getProgramDerivedAddress({ programAddress: perc, seeds: ['dvlt', enc.encode(dex)] })
  await must([plain(action(bytes(0, 0), [s(d, true), s(payer, true), r(mint), w(dexVault), r(TOKEN), r(v3.SYSTEM_PROGRAM)]))])
  svm.warpToSlot(55n) // a real chain is never at slot 0
  market = await fresh(MARKET_SIZE)
  const terms = [500n, 250n, 50n, 2n, 5n, 1_000n * COIN, 9000n, USD, 0n, 5000n]
  const nobody = enc.encode(payer.address)
  await must([plain(action(bytes(2, ...terms, nobody, nobody, nobody, nobody), [w(dex), s(market, true), r(mint), r(oracle.address)]))])
  svm.warpToSlot(100n)
  await must([plain(action(bytes(4, PRICE), [w(market.address), s(oracle)]))])

  mldsa = v3.newKey(new Uint8Array(32).fill(7))
  wallet = v3.walletFromSecret(new Uint8Array(32).fill(9))
  const made = await v3.vaultFor(program, mldsa.publicKey, wallet.publicKey)
  vault = made.vault
  await must(v3.createVaultIxs({ program, payer, ...made, mldsaPublicKey: mldsa.publicKey, walletPublicKey: wallet.publicKey }))
  svm.airdrop(vault, lamports(1_000_000_000n))
  vaultUsdc = (await generateKeyPairSigner()).address
  otherUsdc = (await generateKeyPairSigner()).address
  account(vaultUsdc, TOKEN, tokenAccount(vault, 500n * USD))
  account(otherUsdc, TOKEN, tokenAccount(other.address, 500n * USD))
  mine = await fresh(PORTFOLIO_SIZE)
  theirs = await fresh(PORTFOLIO_SIZE)
  await must([plain(action(bytes(5), [r(dex), s(theirs, true), s(other)]))])
  await must([plain(action(bytes(6, 500n * USD), [r(dex), w(theirs.address), s(other), w(otherUsdc), r(mint), w(dexVault), r(TOKEN)]))])
})

const me = () => ({ p: mine.address, who: { address: vault, signer: true } })
const them = () => ({ p: theirs.address, who: s(other) })

test('the vault opens a Percolator account with both signatures', { skip }, () => ok('open account', open()))
/** After the instruction the vault's USDC account still holds at least `atLeast`. */
const floor = (a, atLeast) => ({ ...a, guard: { program: guard, floors: [{ account: vaultUsdc, atLeast }] } })

test('the vault deposits USDC', { skip }, async () => {
  // The signed floor: of 500 USDC, at least 400 must stay. A deposit of 100 passes, a higher floor refuses it.
  const over = await own('refused', floor(deposit(100n * USD), 401n * USD))
  assert.equal(over.ok, false)
  assert.ok(over.logs.includes(`Program ${guard} failed: custom program error: 0x4`), over.logs)
  assert.equal(u64(vaultUsdc, 64), 500n * USD)
  await ok('deposit', floor(deposit(100n * USD), 400n * USD))
  assert.equal(u64(vaultUsdc, 64), 400n * USD)
})
test('the wallet alone can not open a position', { skip }, async () => {
  const res = await own('refused', trade(me(), them(), COIN / 10n), { ml: v3.newKey(new Uint8Array(32).fill(1)) })
  assert.equal(res.ok, false)
  assert.equal(v3.ERRORS[res.code], 'BadSignature', res.logs)
  assert.equal(position(mine.address), null)
})
test('the vault goes long 0.1 coin', { skip }, async () => {
  await ok('long', trade(me(), them(), COIN / 10n))
  assert.equal(position(mine.address).contracts, COIN / 10n)
  assert.notEqual(position(theirs.address), null)
})
test('the vault closes the position and takes money out', { skip }, async () => {
  await ok('close', trade(them(), me(), COIN / 10n))
  const left = position(mine.address)
  assert.ok(left === null || left.contracts === 0n)
  await ok('withdraw', floor(withdraw(90n * USD, left ? [market.address] : []), 490n * USD))
  assert.equal(u64(vaultUsdc, 64), 490n * USD)
})
