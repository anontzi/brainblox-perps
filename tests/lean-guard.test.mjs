// The balance guard written in Lean, called directly in LiteSVM. Needs lean/build/guard.so (./lean/build.sh).
import { test } from 'node:test'
import assert from 'node:assert/strict'
import { existsSync } from 'node:fs'
import { LiteSVM, FailedTransactionMetadata } from 'litesvm'
import {
  generateKeyPairSigner, createTransactionMessage, setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash,
  appendTransactionMessageInstructions, signTransactionMessageWithSigners, pipe, lamports, getAddressEncoder, AccountRole,
} from '@solana/kit'

const SO = new URL('../lean/build/guard.so', import.meta.url).pathname
const skip = existsSync(SO) ? false : 'guard.so is not there yet'
const TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA'
const TOKEN_2022 = 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb'
const enc = getAddressEncoder()

/** Runs the guard on one account and returns 'ok' or the error code. */
async function run({ amount = 100n, floor = 100n, program = TOKEN, size = 165, change = () => {}, wrongOwner = false }) {
  const svm = new LiteSVM()
  const [guard, payer, owner, other, token] = await Promise.all([1, 2, 3, 4, 5].map(() => generateKeyPairSigner()))
  svm.addProgramFromFile(guard.address, SO)
  svm.airdrop(payer.address, lamports(1_000_000_000n))
  const d = new Uint8Array(size)
  d.set(enc.encode(wrongOwner ? other.address : owner.address), 32)
  new DataView(d.buffer).setBigUint64(64, amount, true)
  d[108] = 1
  change(d)
  svm.setAccount({ address: token.address, data: d, executable: false, lamports: lamports(10_000_000n), programAddress: program, space: BigInt(size) })
  const data = new Uint8Array(8)
  new DataView(data.buffer).setBigUint64(0, floor, true)
  const msg = pipe(
    createTransactionMessage({ version: 0 }),
    m => setTransactionMessageFeePayerSigner(payer, m),
    m => setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 0n }, m),
    m => appendTransactionMessageInstructions([{
      programAddress: guard.address,
      accounts: [{ address: token.address, role: AccountRole.READONLY }, { address: owner.address, role: AccountRole.READONLY }],
      data,
    }], m),
  )
  const res = svm.sendTransaction(await signTransactionMessageWithSigners(msg))
  if (!(res instanceof FailedTransactionMetadata)) return 'ok'
  const m = res.meta().logs().join('\n').match(/custom program error: 0x([0-9a-f]+)/)
  return m ? parseInt(m[1], 16) : String(res.err())
}

test('a balance at or above the floor passes', { skip }, async () => {
  assert.equal(await run({ amount: 100n, floor: 100n }), 'ok')
  assert.equal(await run({ amount: 2n ** 63n, floor: 5n }), 'ok')
  assert.equal(await run({ program: TOKEN_2022 }), 'ok')
  assert.equal(await run({ program: TOKEN_2022, size: 182, change: d => { d[165] = 2 } }), 'ok')
})
test('a balance under the floor fails', { skip }, async () => {
  assert.equal(await run({ amount: 99n, floor: 100n }), 4)
})
test('another owner, a delegate or a close authority fails', { skip }, async () => {
  assert.equal(await run({ wrongOwner: true }), 2)
  assert.equal(await run({ change: d => { d[72] = 1 } }), 3)
  assert.equal(await run({ change: d => { d[129] = 1 } }), 3)
})
test('an account that is not a live token account fails', { skip }, async () => {
  assert.equal(await run({ program: '11111111111111111111111111111111' }), 1)
  assert.equal(await run({ size: 82 }), 1)
  assert.equal(await run({ change: d => { d[108] = 0 } }), 1)
  assert.equal(await run({ program: TOKEN_2022, size: 182, change: d => { d[165] = 1 } }), 1)
})
