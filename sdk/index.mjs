// Brainblox vault v3 (experiment): both signatures lock one exact instruction of another program.
import { ml_dsa44 } from '@noble/post-quantum/ml-dsa.js'
import { ed25519 } from '@noble/curves/ed25519.js'
import { sha256 } from '@noble/hashes/sha2.js'
import { bytesToHex } from '@noble/hashes/utils.js'
import { getAddressEncoder, getAddressDecoder, getProgramDerivedAddress, AccountRole, address } from '@solana/kit'

export const ORDER_LEN = 165
export const SIGNATURE_LEN = 2420
export const VAULT_LEN = 20624
export const NETWORK = { devnet: 1, mainnet: 2 }
export const ED25519_PROGRAM = address('Ed25519SigVerify111111111111111111111111111')
export const SYSTEM_PROGRAM = address('11111111111111111111111111111111')
export const INSTRUCTIONS_SYSVAR = address('Sysvar1nstructions1111111111111111111111111')
export const ERRORS = ['', 'BadInstruction', 'BadAccounts', 'WrongVaultAddress', 'VaultExists', 'NotAVault', 'WrongDomain', 'WrongNetwork',
  'WrongProgram', 'WrongVault', 'WrongTarget', 'WrongAction', 'WrongOrderNumber', 'Expired', 'NoWalletSignature', 'BadSignature', 'NotEnoughFunds']

const enc = getAddressEncoder(), dec = getAddressDecoder()
const concat = parts => { const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0)); let at = 0; for (const p of parts) { out.set(p, at); at += p.length } return out }

export const newKey = seed => ml_dsa44.keygen(seed)
export function walletFromSecret(secret) {
  const publicKey = ed25519.getPublicKey(secret)
  return { secret, publicKey, address: dec.decode(publicKey) }
}
function keyHash(mldsaPublicKey, walletPublicKey) {
  const keys = concat([mldsaPublicKey, walletPublicKey])
  return { keys, hash: sha256(keys) }
}
export async function vaultFor(program, mldsaPublicKey, walletPublicKey) {
  const { hash } = keyHash(mldsaPublicKey, walletPublicKey)
  const [vault, bump] = await getProgramDerivedAddress({ programAddress: program, seeds: ['vault3', hash] })
  return { vault, bump }
}

export function createVaultIxs({ program, payer, bump, vault, mldsaPublicKey, walletPublicKey }) {
  const { keys, hash } = keyHash(mldsaPublicKey, walletPublicKey)
  const accounts = [
    { address: payer.address, role: AccountRole.WRITABLE_SIGNER, signer: payer },
    { address: vault, role: AccountRole.WRITABLE },
    { address: SYSTEM_PROGRAM, role: AccountRole.READONLY },
  ]
  const grow = concat([Uint8Array.of(0, bump), hash])
  const lock = concat([Uint8Array.of(1, bump), keys])
  return [
    ...Array.from({ length: Math.ceil(VAULT_LEN / 10240) }, () => ({ programAddress: program, accounts, data: grow })),
    { programAddress: program, accounts: accounts.slice(0, 2), data: lock },
  ]
}

const flagsOf = a => (a.signer ? 1 : 0) | (a.writable ? 2 : 0)

/** The floors as the program reads them: k, then k x (account index, floor). */
function floorsOf(action) {
  const floors = action.guard?.floors ?? []
  return concat([Uint8Array.of(floors.length), ...floors.flatMap(f => {
    const at = action.accounts.findIndex(a => a.address === f.account)
    if (at < 0) throw new Error('a floor must be on one of the instruction accounts')
    const least = new Uint8Array(8)
    new DataView(least.buffer).setBigUint64(0, BigInt(f.atLeast), true)
    return [Uint8Array.of(at), least]
  })])
}
const guardProgram = action => (action.guard?.floors.length ? action.guard.program : null)

/** `action` = { program, accounts: [{ address, signer, writable, keypair? }], data,
 *               guard?: { program, floors: [{ account, atLeast }] } }.
 * A floor means: after the instruction, that token account of the vault still holds at least `atLeast`. At most 2. */
export function actionHash(action) {
  return sha256(concat([
    Uint8Array.of(action.accounts.length),
    ...action.accounts.flatMap(a => [enc.encode(a.address), Uint8Array.of(flagsOf(a))]),
    floorsOf(action),
    ...(guardProgram(action) ? [enc.encode(guardProgram(action))] : []),
    action.data,
  ]))
}

export function encodeOrder({ network, program, vault, number, expires, action, fee = 0n }) {
  const o = new Uint8Array(ORDER_LEN)
  const v = new DataView(o.buffer)
  o.set(new TextEncoder().encode('bloxvault-v3'), 0)
  o[12] = network
  o.set(enc.encode(program), 13)
  o.set(enc.encode(vault), 45)
  v.setBigUint64(77, BigInt(number), true)
  v.setBigInt64(85, BigInt(expires), true)
  o.set(enc.encode(action.program), 93)
  o.set(actionHash(action), 125)
  v.setBigUint64(157, BigInt(fee), true)
  return o
}

export const walletMessage = order => new TextEncoder().encode('BloxVault v3 order ' + bytesToHex(sha256(order)))
export const signWallet = (order, walletSecret) => ed25519.sign(walletMessage(order), walletSecret)
export const signOrder = (order, mldsaSecret) => ml_dsa44.sign(order, mldsaSecret)

export function ed25519Ix({ walletPublicKey, walletSignature, message }) {
  const KEY = 16, SIG = KEY + 32, MSG = SIG + 64
  const d = new Uint8Array(MSG + message.length)
  const v = new DataView(d.buffer)
  d[0] = 1
  ;[SIG, 0xffff, KEY, 0xffff, MSG, message.length, 0xffff].forEach((x, i) => v.setUint16(2 + 2 * i, x, true))
  d.set(walletPublicKey, KEY)
  d.set(walletSignature, SIG)
  d.set(message, MSG)
  return { programAddress: ED25519_PROGRAM, accounts: [], data: d }
}

export function actIx({ program, executor, vault, order, signature, action }) {
  const inner = action.accounts.map(a => {
    // The vault signs inside the program, never in the transaction.
    const signer = a.signer && a.address !== vault
    const role = signer ? (a.writable ? AccountRole.WRITABLE_SIGNER : AccountRole.READONLY_SIGNER)
      : (a.writable ? AccountRole.WRITABLE : AccountRole.READONLY)
    return { address: a.address, role, ...(signer ? { signer: a.keypair } : {}) }
  })
  return {
    programAddress: program,
    accounts: [
      { address: executor.address, role: AccountRole.WRITABLE_SIGNER, signer: executor },
      { address: vault, role: AccountRole.WRITABLE },
      { address: INSTRUCTIONS_SYSVAR, role: AccountRole.READONLY },
      { address: action.program, role: AccountRole.READONLY },
      ...inner,
      ...(guardProgram(action) ? [{ address: guardProgram(action), role: AccountRole.READONLY }] : []),
    ],
    data: concat([Uint8Array.of(2), order, signature, Uint8Array.of(action.accounts.length),
      Uint8Array.from(action.accounts.map(flagsOf)), floorsOf(action), action.data]),
  }
}

export function nextNumber(data) {
  return new DataView(data.buffer, data.byteOffset, data.length).getBigUint64(VAULT_LEN - 8, true)
}
