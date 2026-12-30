// The v3 gate in LiteSVM, with a token transfer as the instruction the vault carries out.
// Build first: npm run build
import { test, before } from 'node:test'
import assert from 'node:assert/strict'
import { LiteSVM, FailedTransactionMetadata } from 'litesvm'
import {
  generateKeyPairSigner, createTransactionMessage, setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash,
  setTransactionMessageConfig, appendTransactionMessageInstructions, signTransactionMessageWithSigners, pipe, lamports,
  getAddressEncoder, getBase64EncodedWireTransaction,
} from '@solana/kit'
import * as v3 from '../sdk/index.mjs'

const SO = new URL('../program/target/deploy/bloxvault_v3.so', import.meta.url).pathname
const TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA'
const enc = getAddressEncoder()
let svm, program, payer, executor, mldsa, wallet, vault, mint, vaultToken, destToken, otherToken, lastSize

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

function setToken(key, data) {
  svm.setAccount({ address: key, data, executable: false, lamports: lamports(10_000_000n), programAddress: TOKEN, space: BigInt(data.length) })
}
function tokenAccount(owner, amount) {
  const d = new Uint8Array(165)
  d.set(enc.encode(mint), 0); d.set(enc.encode(owner), 32)
  new DataView(d.buffer).setBigUint64(64, amount, true)
  d[108] = 1
  return d
}
const held = k => new DataView(Uint8Array.from(svm.getAccount(k).data).buffer).getBigUint64(64, true)
const number = () => v3.nextNumber(svm.getAccount(vault).data)

const transfer = (amount, dest = destToken) => {
  const data = new Uint8Array(9)
  data[0] = 3
  new DataView(data.buffer).setBigUint64(1, amount, true)
  return { program: TOKEN, data, accounts: [
    { address: vaultToken, writable: true }, { address: dest, writable: true }, { address: vault, signer: true }] }
}
const order = (action, over = {}) => v3.encodeOrder({ network: v3.NETWORK.devnet, program, vault, number: number(),
  expires: svm.getClock().unixTimestamp + 600n, action, ...over })
/** The transaction's two instructions; `sign` and `sent` let a test sign one thing and send another. */
function ixs(action, { o = order(action), ml = mldsa, w = wallet, sent = action } = {}) {
  return [
    v3.ed25519Ix({ walletPublicKey: w.publicKey, walletSignature: v3.signWallet(o, w.secret), message: v3.walletMessage(o) }),
    v3.actIx({ program, executor, vault, order: o, signature: v3.signOrder(o, ml.secretKey), action: sent }),
  ]
}
const refused = async (list, name) => {
  const before = [held(vaultToken), number()]
  const r = await send(executor, list)
  assert.equal(r.ok, false, 'should be refused')
  assert.equal(v3.ERRORS[r.code], name, r.err + '\n' + r.logs)
  assert.deepEqual([held(vaultToken), number()], before, 'nothing may change')
}

before(async () => {
  svm = new LiteSVM()
  program = (await generateKeyPairSigner()).address
  svm.addProgramFromFile(program, SO)
  payer = await generateKeyPairSigner(); executor = await generateKeyPairSigner()
  svm.airdrop(payer.address, lamports(20_000_000_000n)); svm.airdrop(executor.address, lamports(20_000_000_000n))
  mldsa = v3.newKey(new Uint8Array(32).fill(7))
  wallet = v3.walletFromSecret(new Uint8Array(32).fill(9))
  const made = await v3.vaultFor(program, mldsa.publicKey, wallet.publicKey)
  vault = made.vault
  const r = await send(payer, v3.createVaultIxs({ program, payer, ...made, mldsaPublicKey: mldsa.publicKey, walletPublicKey: wallet.publicKey }))
  assert.ok(r.ok, r.logs)
  svm.airdrop(vault, lamports(1_000_000_000n))
  ;[mint, vaultToken, destToken, otherToken] = await Promise.all([1, 2, 3, 4].map(async () => (await generateKeyPairSigner()).address))
  const m = new Uint8Array(82); m[44] = 6; m[45] = 1
  setToken(mint, m)
  setToken(vaultToken, tokenAccount(vault, 1_000_000n))
  setToken(destToken, tokenAccount(payer.address, 0n))
  setToken(otherToken, tokenAccount(payer.address, 0n))
})

test('with both signatures the vault carries out the signed instruction and pays the fee', async () => {
  const action = transfer(1000n)
  const before = svm.getBalance(executor.address)
  const r = await send(executor, ixs(action, { o: order(action, { fee: 1_000_000n }) }))
  assert.ok(r.ok, r.logs)
  assert.equal(held(destToken), 1000n)
  assert.equal(number(), 1n)
  assert.ok(svm.getBalance(executor.address) > before)
  console.log(`  compute units ${r.cu}, transaction ${lastSize} bytes`)
})
test('the wallet with another ML-DSA key is refused', () => refused(ixs(transfer(1000n), { ml: v3.newKey(new Uint8Array(32).fill(1)) }), 'BadSignature'))
test('the ML-DSA key with another wallet is refused', () => refused(ixs(transfer(1000n), { w: v3.walletFromSecret(new Uint8Array(32).fill(2)) }), 'NoWalletSignature'))
test('without the wallet check instruction it is refused', () => refused(ixs(transfer(1000n)).slice(1), 'NoWalletSignature'))
test('another amount than the signed one is refused', () => refused(ixs(transfer(1000n), { sent: transfer(999_000n) }), 'WrongAction'))
test('another destination than the signed one is refused', () => refused(ixs(transfer(1000n), { sent: transfer(1000n, otherToken) }), 'WrongAction'))
test('changed account flags are refused', () => {
  const sent = transfer(1000n); sent.accounts[1].writable = false
  return refused(ixs(transfer(1000n), { sent }), 'WrongAction')
})
test('an order runs only once', async () => {
  const list = ixs(transfer(5n))
  assert.ok((await send(executor, list)).ok)
  await refused(list, 'WrongOrderNumber')
})
test('an expired order is refused', () => refused(ixs(transfer(1n), { o: order(transfer(1n), { expires: -1n }) }), 'Expired'))
test('the program can not be its own target', () => refused(ixs({ ...transfer(1n), program }), 'WrongTarget'))
test('a failing inner instruction uses no order number', async () => {
  const before = [held(vaultToken), number()]
  const r = await send(executor, ixs(transfer(10_000_000n)))
  assert.equal(r.ok, false)
  assert.deepEqual([held(vaultToken), number()], before)
})
