// The ML-DSA-44 verifier alone (lean/MlDsa.lean) against signatures from @noble/post-quantum.
import { test } from 'node:test'
import assert from 'node:assert/strict'
import { existsSync } from 'node:fs'
import { LiteSVM } from 'litesvm'
import { address, generateKeyPairSigner, lamports, pipe, createTransactionMessage, setTransactionMessageFeePayerSigner, appendTransactionMessageInstructions, signTransactionMessageWithSigners, AccountRole } from '@solana/kit'
import { ml_dsa44 } from '@noble/post-quantum/ml-dsa.js'
import { shake128, shake256 } from '@noble/hashes/sha3.js'

const Q = 8380417n, SO = new URL('../lean/build/mldsa.so', import.meta.url).pathname
const skip = !existsSync(SO) && 'run lean/build.sh first'
const br = i => parseInt([...i.toString(2).padStart(8, '0')].reverse().join(''), 2)
const pow = (b, e) => { let r = 1n; while (e) { if (e & 1) r = r * b % Q; b = b * b % Q; e >>= 1 } return r }
const zetas = Array.from({ length: 256 }, (_, i) => pow(1753n, br(i)))
function ntt(a) {
  for (let len = 128, m = 0; len >= 1; len >>= 1)
    for (let start = 0; start < 256; start += 2 * len) {
      const z = zetas[++m]
      for (let j = start; j < start + len; j++) { const t = z * a[j + len] % Q; a[j + len] = (a[j] + Q - t) % Q; a[j] = (a[j] + t) % Q }
    }
  return a
}
// Prepared key: ExpandA(rho) (already in the NTT domain), NTT(t1 * 2^13), tr = H(pk, 64), zetas.
function prepare(pk) {
  const out = new Uint8Array(21568), dv = new DataView(out.buffer)
  const put = (off, poly) => poly.forEach((c, i) => dv.setUint32(off + i * 4, Number(c), true))
  const rho = pk.slice(0, 32)
  for (let r = 0; r < 4; r++) for (let s = 0; s < 4; s++) {
    const xof = shake128.create({}).update(rho).update(Uint8Array.of(s, r))
    const a = []
    while (a.length < 256) { const b = xof.xof(3); const v = b[0] | (b[1] << 8) | ((b[2] & 0x7f) << 16); if (v < 8380417) a.push(BigInt(v)) }
    put(r * 4096 + s * 1024, a)
  }
  for (let r = 0; r < 4; r++) {
    const t = []
    for (let i = 0; i < 256; i++) {
      let v = 0
      for (let b = 0; b < 10; b++) { const bit = i * 10 + b; v |= ((pk[32 + r * 320 + (bit >> 3)] >> (bit & 7)) & 1) << b }
      t.push(BigInt(v) * 8192n % Q)
    }
    put(16384 + r * 1024, ntt(t))
  }
  out.set(shake256(pk, { dkLen: 64 }), 20480)
  put(20544, zetas)
  return out
}

let svm, payer, program
async function run(key, sig, msg) {
  const data = new Uint8Array(37888)
  data.set(key, 0); data.set(sig, 21568); data.set(msg, 23992)
  const acc = (await generateKeyPairSigner()).address
  svm.setAccount({ address: acc, data, executable: false, lamports: lamports(1_000_000_000n), programAddress: program, space: BigInt(data.length) })
  const limit = new Uint8Array(5); limit[0] = 2; new DataView(limit.buffer).setUint32(1, 1_400_000, true)
  const tx = pipe(createTransactionMessage({ version: 0 }), m => setTransactionMessageFeePayerSigner(payer, m), m => svm.setTransactionMessageLifetimeUsingLatestBlockhash(m),
    m => appendTransactionMessageInstructions([{ programAddress: address('ComputeBudget111111111111111111111111111111'), data: limit }, { programAddress: program, accounts: [{ address: acc, role: AccountRole.WRITABLE }], data: new Uint8Array(0) }], m))
  const res = svm.sendTransaction(await signTransactionMessageWithSigners(tx))
  const failed = res.constructor.name.startsWith('Failed')
  const meta = failed ? res.meta() : res
  return { ok: !failed, cu: Number(meta.computeUnitsConsumed()), err: failed ? String(res.err()) : '', logs: meta.logs() }
}

const flip = (x, i) => { const y = Uint8Array.from(x); y[i] ^= 1; return y }

test('100 signatures verify; one flipped bit anywhere is refused', { skip }, async () => {
  svm = new LiteSVM()
  payer = await generateKeyPairSigner()
  svm.airdrop(payer.address, lamports(10_000_000_000n))
  program = (await generateKeyPairSigner()).address
  svm.addProgramFromFile(program, SO)
  const cus = []
  for (let n = 0; n < 100; n++) {
    const keys = ml_dsa44.keygen(shake256(new TextEncoder().encode('seed' + n), { dkLen: 32 }))
    const msg = shake256(new TextEncoder().encode('msg' + n), { dkLen: 32 })
    const sig = ml_dsa44.sign(msg, keys.secretKey)
    const key = prepare(keys.publicKey)
    const good = await run(key, sig, msg)
    assert.ok(good.ok, `valid signature ${n} refused: ${good.err}`)
    cus.push(good.cu)
    if (n >= 20) continue
    for (const [name, k, s, m] of [['c', key, flip(sig, 0), msg], ['z', key, flip(sig, 40 + n * 100), msg], ['h', key, flip(sig, 2336 + n), msg],
      ['count', key, flip(sig, 2416 + (n % 4)), msg], ['msg', key, sig, flip(msg, n)], ['A', flip(key, 4 * n), sig, msg], ['t1', flip(key, 16384 + 4 * n), sig, msg], ['tr', flip(key, 20480 + n), sig, msg]])
      assert.equal((await run(k, s, m)).ok, false, `changed ${name} accepted (${n})`)
  }
  cus.sort((a, b) => a - b)
  console.log(`verify CU: min ${cus[0]} median ${cus[50]} max ${cus.at(-1)}`)
})
