import Examples.Guard
/-! What a successful guard implies, proved by the Lean kernel about the program in `Guard`. -/
open LeanSVM
namespace Guard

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

/-- `x` was read by `m` at some point of the run. -/
def Read {α} (m : SolanaM α) (x : α) : Prop := ∃ a b, m a = .ok x b

/-- **A guard that succeeds met the signed floor.** The balance it read from the token account is at least the
floor in the instruction data, the account's token owner is the second account, and it had no delegate and no
close authority.

Not stated here: that the account is owned by a token program (the program checks it), and that the compiled
bytes behave like this Lean program. -/
theorem floor_holds (input : Ptr) (s t : SvmState) (h : check input s = .ok () t) :
    ∃ (token authority : AccountView) (ix : LeanSVM.ByteSlice) (programId : Ptr) (floor amount : UInt64),
      Read (Input.parse2 input) (token, authority, ix, programId) ∧
      Read (loadU64 ix.ptr 0) floor ∧
      Read (loadU64 (AccountView.dataPtr token) 64) amount ∧
      floor ≤ amount ∧
      Read (pubkeyEq (AccountView.dataPtr token + 32) (AccountView.keyPtr authority)) true ∧
      Read (loadU32 (AccountView.dataPtr token) 72) 0 ∧
      Read (loadU32 (AccountView.dataPtr token) 129) 0 := by
  unfold check at h
  obtain ⟨⟨token, authority, ix, programId⟩, _, parsed, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- authority is not a duplicate
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- instruction length
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- token program
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- data length
  obtain ⟨_, _, _, h⟩ := bind_ok h          -- token account shape
  obtain ⟨same, _, isSame, h⟩ := bind_ok h
  obtain ⟨_, _, sameReq, h⟩ := bind_ok h
  obtain ⟨delegate, _, readDelegate, h⟩ := bind_ok h
  obtain ⟨_, _, delegateReq, h⟩ := bind_ok h
  obtain ⟨closer, _, readCloser, h⟩ := bind_ok h
  obtain ⟨_, _, closerReq, h⟩ := bind_ok h
  obtain ⟨floor, _, readFloor, h⟩ := bind_ok h
  obtain ⟨amount, _, readAmount, h⟩ := bind_ok h
  have hs := (require_ok sameReq).1
  have hd := eq_of_beq (require_ok delegateReq).1
  have hc := eq_of_beq (require_ok closerReq).1
  have hf := of_decide_eq_true (require_ok h).1
  subst hs hd hc
  exact ⟨token, authority, ix, programId, floor, amount, ⟨_, _, parsed⟩, ⟨_, _, readFloor⟩,
    ⟨_, _, readAmount⟩, hf, ⟨_, _, isSame⟩, ⟨_, _, readDelegate⟩, ⟨_, _, readCloser⟩⟩

#print axioms floor_holds

end Guard
