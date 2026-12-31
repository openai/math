module

public import OAI.Tactic.SIMD.Vertical.Core

/-!
# Vertical SIMD: equality by OR reduction
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

/-- OR reduction of `2^p` planes, by folding in half.
For speed, the high half isn't masked (assume bounded input for performance only). -/
def orFold (n p : Nat) : Nat → Nat :=
  p.rec (fun x => x) fun q ih x =>
    let b := Nat.mul (one q) n
    ih (Nat.lor (cut b x) (x.shiftRight b))

def nonzero (n w x : Nat) := orFold n (depth w) (cut (w.mul n) x)
def eq (n w x y : Nat) := Nat.xor (nonzero n w (Nat.xor x y)) (mask n)

theorem testBit_orFold {n p x i : Nat} (hi : i < n) :
    (orFold n p x).testBit i = false ↔ ∀ k < 2^p, x.testBit (k*n+i) = false := by
  induction p generalizing x with
  | zero =>
    change x.testBit i = false ↔ _
    simp
  | succ p ih =>
    change (orFold n p (cut (one p*n) x ||| (x >>> (one p*n)))).testBit i = false ↔ _
    rw [ih, one_eq, Nat.pow_succ]
    simp only [Nat.testBit_or, testBit_cut_v hi, testBit_shr_v, Bool.or_eq_false_iff]
    constructor
    · intro h k hk
      by_cases h' : k < 2^p
      · simpa [h'] using (h k h').1
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h')
        exact (h j (by omega)).2
    · intro h k hk
      rw [h k (by omega), Bool.false_and]
      exact ⟨rfl, h _ (by omega)⟩

theorem testBit_nonzero {n w x i : Nat} (hi : i < n) :
    (nonzero n w x).testBit i = false ↔ ∀ k < w, x.testBit (k*n+i) = false := by
  rw [nonzero, testBit_orFold hi]
  change (∀ k < _, (cut (w*n) x).testBit _ = false) ↔ _
  simp only [testBit_cut_v hi]
  constructor
  · intro h k hk
    simpa [hk] using h k (Nat.lt_of_lt_of_le hk (le_pow_depth w))
  · intro h k _
    by_cases hk : k < w <;> simp [hk, h]

theorem lane_eq {n w x y i : Nat} (hi : i < n) :
    lane n 1 (eq n w x y) i = BitVec.ofBool (lane n w x i == lane n w y i) := by
  rw [lane_one_bit]
  apply congrArg
  apply Bool.eq_iff_iff.mpr
  change ((nonzero n w (x ^^^ y)) ^^^ (mask n)).testBit i = true ↔ _
  rw [Nat.testBit_xor, testBit_mask, decide_eq_true hi, Bool.xor_true,
    Bool.not_eq_true', testBit_nonzero hi, beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [lane_getLsbD hk, lane_getLsbD hk]
    simpa using h k hk
  · intro h k hk
    rw [Nat.testBit_xor,
      ← lane_getLsbD hk, ← lane_getLsbD hk, h]
    simp

end OAI.Tactic.SIMD.Vertical
