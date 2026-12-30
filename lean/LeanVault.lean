import Examples.MlDsa
/-! A SOL vault that needs two signatures for every withdrawal: the owner's wallet signs the transaction,
and an ML-DSA-44 signature covers the exact withdrawal. The funds are the vault account's own lamports.

Instructions, told apart by the number of accounts:
  1  prepare   [vault]                            one step of preparing the ML-DSA key; anyone may call it
  2  init      [vault signer, owner signer]       data: network u64 | ML-DSA public key (1312)
  3  withdraw  [vault, owner signer, destination] data: expiry slot u64 | amount u64 | signature (2420) -/
open LeanSVM MlDsa
namespace LeanVault

/-- "bxleanv1" -/
def MAGIC : UInt64 := 0x31766e61656c7862
/-- "bxvault1" -/
def DOMAIN : UInt64 := 0x31746c7561767862
def SIZE : UInt64 := 36456
def READY : UInt64 := 22
def ERR_STATE : UInt64 := 2
def ERR_OWNER : UInt64 := 3
def ERR_EXPIRED : UInt64 := 4

/-! Account layout: magic 0 | owner 8 | network 40 | nonce 48 | step 56 | public key 64 |
prepared key 1376 | workspace 22944 | message 36344. -/

/-- `zetas[brv8 i] = 1753^i mod q`. -/
@[noinline] def zetas (out x i n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    let a := ((i &&& 0xF0) >>> 4) ||| ((i &&& 0x0F) <<< 4)
    let b := ((a &&& 0xCC) >>> 2) ||| ((a &&& 0x33) <<< 2)
    let r := ((b &&& 0xAA) >>> 1) ||| ((b &&& 0x55) <<< 1)
    storeU32 (out + (r &&& 255) * 4) 0 x.toUInt32
    zetas out ((x * 1753) % Q) (i + 1) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

/-- `RejNTTPoly`: the next unread byte of the block is at `st`, the number of coefficients so far at `st + 8`. -/
@[noinline] def sample (s out st fuel : UInt64) : SolanaM Unit := do
  if h : fuel == 0 then return ()
  else
    let pos ← loadU64 st 0
    let count ← loadU64 st 8
    if count < 256 then
      if pos >= 168 then
        permute s
        storeU64 st 0 0
      else
        storeU64 st 0 (pos + 3)
        let at_ := s + (pos &&& 255)
        let v := (← loadU8 at_ 0).toUInt64 ||| ((← loadU8 at_ 1).toUInt64 <<< 8)
          ||| (((← loadU8 at_ 2).toUInt64 &&& 0x7F) <<< 16)
        if v < 8380417 then
          storeU32 (out + (count &&& 255) * 4) 0 v.toUInt32
          storeU64 st 8 (count + 1)
    sample s out st (fuel - 1)
termination_by fuel.toNat
decreasing_by exact dec1 fuel h

/-- One polynomial of the matrix: `SHAKE128(rho || s || r)`. -/
@[noinline] def matrixPoly (pk out work k : UInt64) : SolanaM Unit := do
  let s := work
  let st := work + 200
  zero s 25
  copyWords s pk 4
  storeU8 s 32 (k &&& 3).toUInt8
  storeU8 s 33 ((k >>> 2) &&& 3).toUInt8
  storeU8 s 34 0x1F
  storeU8 s 167 0x80
  permute s
  storeU64 st 0 0
  storeU64 st 8 0
  sample s out st 400
  SolanaM.require ((← loadU64 st 8) == 256) ERR_STATE

/-- Ten-bit coefficients, four in five bytes, times `2^13`. -/
@[noinline] def unpackT1 (out src n : UInt64) : SolanaM Unit := do
  if h : n == 0 then return ()
  else
    let v := (← loadU32 src 0).toUInt64 ||| ((← loadU8 src 4).toUInt64 <<< 32)
    storeU32 out 0 (((v &&& 0x3FF) * 8192) % Q).toUInt32
    storeU32 out 4 ((((v >>> 10) &&& 0x3FF) * 8192) % Q).toUInt32
    storeU32 out 8 ((((v >>> 20) &&& 0x3FF) * 8192) % Q).toUInt32
    storeU32 out 12 ((((v >>> 30) &&& 0x3FF) * 8192) % Q).toUInt32
    unpackT1 (out + 16) (src + 5) (n - 1)
termination_by n.toNat
decreasing_by exact dec1 n h

@[noinline] def t1Poly (p r : UInt64) : SolanaM Unit := do
  let key := p + 1376
  let out := key + 16384 + r * 1024
  unpackT1 out (p + 64 + 32 + r * 320) 64
  ntt out (key + 20544)

@[noinline] def hashKey (p : UInt64) : SolanaM Unit := do
  let s := p + 22944
  shake256 s (p + 64) 1312
  copy64 (p + 1376 + 20480) s

/-- Step `step` of preparing the key: zetas, 16 matrix polynomials, 4 of `t1`, then `tr`. -/
@[noinline] def prepareStep (p step : UInt64) : SolanaM Unit := do
  if step == 0 then zetas (p + 1376 + 20544) 1 0 256
  else if step <= 16 then
    let k := (step - 1) &&& 15
    matrixPoly (p + 64) (p + 1376 + k * 1024) (p + 22944) k
  else if step <= 20 then t1Poly p ((step - 17) &&& 3)
  else hashKey p

/-- The vault account: ours, writable, of the right size. Returns its data. -/
@[inline] def vaultData (vault : AccountView) (programId : Ptr) : SolanaM Ptr := do
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) programId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == SIZE) Err.invalidAccountData
  return AccountView.dataPtr vault

def prepare (input : Ptr) : SolanaM Unit := do
  let (vault, _, programId) ← Input.parse1 input
  let p ← vaultData vault programId
  SolanaM.require ((← loadU64 p 0) == MAGIC) ERR_STATE
  let step ← loadU64 p 56
  SolanaM.require (step < READY) ERR_STATE
  prepareStep p step
  storeU64 p 56 (step + 1)

def init (input : Ptr) : SolanaM Unit := do
  let (vault, owner, ix, programId) ← Input.parse2 input
  AccountView.requireNonDup owner
  let p ← vaultData vault programId
  SolanaM.require ((← loadU64 p 0) == 0) ERR_STATE
  SolanaM.require (← AccountView.isSigner vault) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (ix.len == 1320) Err.invalidInstructionData
  copyWords (p + 64) (ix.ptr + 8) 164
  pubkeyCopy (p + 8) (AccountView.keyPtr owner)
  storeU64 p 40 (← loadU64 ix.ptr 0)
  storeU64 p 48 0
  storeU64 p 56 0
  storeU64 p 0 MAGIC

/-- What ML-DSA signs: `SHAKE256(domain | network | vault | nonce | expiry | destination | amount)`. -/
@[noinline] def order (p vaultKey destKey expiry amount : UInt64) : SolanaM Unit := do
  let msg := p + 36344
  storeU64 msg 0 DOMAIN
  storeU64 msg 8 (← loadU64 p 40)
  pubkeyCopy (msg + 16) vaultKey
  storeU64 msg 48 (← loadU64 p 48)
  storeU64 msg 56 expiry
  pubkeyCopy (msg + 64) destKey
  storeU64 msg 96 amount
  let s := p + 22944
  shake256 s msg 104
  copyWords msg s 4

def withdraw (input : Ptr) : SolanaM Unit := do
  let (vault, owner, third, ix, programId) ← Input.parse3 input
  AccountView.requireNonDup owner
  -- the destination may be the owner's own wallet, never the vault
  let dest ← AccountView.resolveDup third 1 owner
  let p ← vaultData vault programId
  SolanaM.require ((← loadU64 p 0) == MAGIC) ERR_STATE
  SolanaM.require ((← loadU64 p 56) == READY) ERR_STATE
  -- first signature: the owner's wallet signed this transaction
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (p + 8) (AccountView.keyPtr owner)) ERR_OWNER
  SolanaM.require (← AccountView.isWritable dest) Err.invalidAccountData
  SolanaM.require (ix.len == 2436) Err.invalidInstructionData
  let expiry ← loadU64 ix.ptr 0
  let amount ← loadU64 ix.ptr 8
  SolanaM.require ((← getClockSlot) <= expiry) ERR_EXPIRED
  -- second signature: ML-DSA over this exact withdrawal
  order p (AccountView.keyPtr vault) (AccountView.keyPtr dest) expiry amount
  verify (p + 1376) (ix.ptr + 16) (p + 36344) (p + 22944)
  storeU64 p 48 ((← loadU64 p 48) + 1)
  let held ← AccountView.lamports vault
  let left ← checkedSub64 held amount Err.insufficientFunds
  let sum ← checkedAdd64 (← AccountView.lamports dest) amount
  AccountView.setLamports vault left
  AccountView.setLamports dest sum

def entry (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 3 then withdraw input
  else if n == 2 then init input
  else if n == 1 then prepare input
  else SolanaM.require false Err.notEnoughAccountKeys

end LeanVault
