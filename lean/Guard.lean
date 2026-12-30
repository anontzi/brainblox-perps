import LeanSVM.CPI
/-! A balance guard: after an instruction has run, a token account must still hold at least the amount the
owner signed for, and nobody else may have been given control of it. It only reads; it writes nothing.

Accounts: [token account, authority]. Data: floor u64 (little endian).

The guard succeeds only if the token account belongs to SPL Token or Token-2022, is initialized, has
`authority` as its owner, has no delegate and no close authority, and holds at least `floor`. -/
open LeanSVM LeanSVM.CPI
namespace Guard

def ERR_TOKEN : UInt64 := 1
def ERR_AUTHORITY : UInt64 := 2
def ERR_CONTROL : UInt64 := 3
def ERR_BELOW : UInt64 := 4

/-- The program that owns the account is SPL Token or Token-2022. -/
@[noinline] def tokenOwned (owner : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 owner 0
  let w1 ← loadU64 owner 8
  let w2 ← loadU64 owner 16
  let w3 ← loadU64 owner 24
  let classic := w0 == TOKEN_PROG_W0 && w1 == TOKEN_PROG_W1 && w2 == TOKEN_PROG_W2 && w3 == TOKEN_PROG_W3
  let new := w0 == TOKEN_2022_W0 && w1 == TOKEN_2022_W1 && w2 == TOKEN_2022_W2 && w3 == TOKEN_2022_W3
  SolanaM.require (classic || new) ERR_TOKEN

/-- A token account and not a mint: 165 bytes, or longer with Token-2022's account type byte set to 2. -/
@[noinline] def tokenShaped (d : Ptr) (len : UInt64) : SolanaM Unit := do
  SolanaM.require (len >= 165) ERR_TOKEN
  if len > 165 then
    SolanaM.require ((← loadU8 d 165) == 2) ERR_TOKEN
  SolanaM.require ((← loadU8 d 108) == 1) ERR_TOKEN

def check (input : Ptr) : SolanaM Unit := do
  let (token, authority, ix, _) ← Input.parse2 input
  AccountView.requireNonDup authority
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  tokenOwned (AccountView.ownerPtr token)
  let d := AccountView.dataPtr token
  tokenShaped d (← AccountView.dataLen token)
  let same ← pubkeyEq (d + 32) (AccountView.keyPtr authority)
  SolanaM.require same ERR_AUTHORITY
  let delegate ← loadU32 d 72
  SolanaM.require (delegate == 0) ERR_CONTROL
  let closer ← loadU32 d 129
  SolanaM.require (closer == 0) ERR_CONTROL
  let floor ← loadU64 ix.ptr 0
  let amount ← loadU64 d 64
  SolanaM.require (decide (floor <= amount)) ERR_BELOW

def entry (input : Ptr) : SolanaM Unit := check input

end Guard
