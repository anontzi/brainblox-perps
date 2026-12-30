import Examples.LeanVault
/-! What a successful withdrawal implies, proved by the Lean kernel about the program in `LeanVault`. -/
open LeanSVM MlDsa
namespace LeanVault

theorem bind_ok {α β} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {b : β}
    (h : (m >>= f) s = .ok b t) : ∃ a s', m s = .ok a s' ∧ f a s' = .ok b t := by
  change SolanaM.bind m f s = .ok b t at h
  unfold SolanaM.bind at h
  cases hm : m s with
  | ok a s' => rw [hm] at h; exact ⟨a, s', rfl, h⟩
  | err c s' => rw [hm] at h; cases h

theorem require_ok {c : Bool} {code : UInt64} {s t : SvmState}
    (h : SolanaM.require c code s = .ok () t) : c = true ∧ t = s := by
  unfold SolanaM.require at h
  cases c
  · cases h
  · exact ⟨rfl, by cases h; rfl⟩

/-- **A withdrawal that succeeds passed both checks.** The second account signed the transaction and is the
owner the vault stores, and ML-DSA verification returned success over the vault's message buffer.

Not stated here: the order of those checks against the lamport writes, and that `init` and `prepare` leave the
funds alone. -/
theorem withdraw_needs_both (input : Ptr) (s t : SvmState) (h : withdraw input s = .ok () t) :
    ∃ (vault owner third : AccountView) (ix : LeanSVM.ByteSlice) (programId : Ptr) (s₀ : SvmState),
      Input.parse3 input s = .ok (vault, owner, third, ix, programId) s₀ ∧
      (∃ a b, AccountView.isSigner owner a = .ok true b) ∧
      (∃ a b, pubkeyEq (AccountView.dataPtr vault + 8) (AccountView.keyPtr owner) a = .ok true b) ∧
      (∃ a b, verify (AccountView.dataPtr vault + 1376) (ix.ptr + 16) (AccountView.dataPtr vault + 36344)
        (AccountView.dataPtr vault + 22944) a = .ok () b) := by
  unfold withdraw at h
  obtain ⟨⟨vault, owner, third, ix, programId⟩, s₀, parsed, h⟩ := bind_ok h
  dsimp only at h
  refine ⟨vault, owner, third, ix, programId, s₀, parsed, ?_⟩
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- owner is not a duplicate
  obtain ⟨dest, _, _, h⟩ := bind_ok h       -- destination
  obtain ⟨p, _, data, h⟩ := bind_ok h       -- the vault account's data
  have isData : p = AccountView.dataPtr vault := by
    unfold vaultData at data
    obtain ⟨_, _, _, data⟩ := bind_ok data
    obtain ⟨_, _, _, data⟩ := bind_ok data
    obtain ⟨_, _, _, data⟩ := bind_ok data
    obtain ⟨_, _, _, data⟩ := bind_ok data
    obtain ⟨_, _, _, data⟩ := bind_ok data
    obtain ⟨_, _, _, data⟩ := bind_ok data
    cases data; rfl
  subst isData
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- load magic
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- require magic
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- load step
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- require ready
  obtain ⟨signed, _, isSigned, h⟩ := bind_ok h
  obtain ⟨_, _, sigReq, h⟩ := bind_ok h
  obtain ⟨same, _, isOwner, h⟩ := bind_ok h
  obtain ⟨_, _, ownReq, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- destination writable
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- instruction length
  obtain ⟨expiry, _, _, h⟩ := bind_ok h
  obtain ⟨amount, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- clock
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- not expired
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- build the message
  obtain ⟨_, _, verified, h⟩ := bind_ok h
  have hs := (require_ok sigReq).1
  have ho := (require_ok ownReq).1
  subst hs ho
  exact ⟨⟨_, _, isSigned⟩, ⟨_, _, isOwner⟩, ⟨_, _, verified⟩⟩

#print axioms withdraw_needs_both

end LeanVault
