module

public import OAI.Tactic.SIMD.Vertical.Zero

/-!
# Vertical SIMD: unsigned comparison via leading differing bit
-/

@[expose] public section

namespace OAI.Tactic.SIMD.Vertical

/-- Fill suffix OR in parallel by repeated doubling. -/
def tailOr (n p x : Nat) : Nat :=
  p.rec x fun q y => Nat.lor y (y.shiftRight (Nat.mul (one q) n))

def diffs (n w x y : Nat) : Nat :=
  tailOr n (depth w) (cut (w.mul n) (Nat.xor x y))

def wins (n w x y : Nat) : Nat :=
  let d := diffs n w x y
  Nat.land y (Nat.xor d (d.shiftRight n))

def ult (n w x y : Nat) : Nat :=
  nonzero n w (wins n w x y)

theorem testBit_tailOr {n p x i k : Nat} :
    (tailOr n p x).testBit (k*n+i) = false ↔
    ∀ j < 2^p, x.testBit ((k+j)*n+i) = false := by
  induction p generalizing k with
  | zero => change (x.testBit _ = false) ↔ _; simp
  | succ p ih =>
    change (tailOr n p x ||| (tailOr n p x >>> (one p*n))).testBit _ = false ↔ _
    rw [Nat.testBit_or, testBit_shr_v, Bool.or_eq_false_iff, ih, ih, one_eq,
      Nat.pow_succ, Nat.add_comm (2^p) k]
    simp only [Nat.add_assoc]
    constructor
    · rintro ⟨l,r⟩ j h
      by_cases b : j < 2^p
      · exact l j b
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
        exact r _ (by omega)
    · intro h; constructor <;> intro j hj <;> exact h _ (by omega)

private def q (n w x i k : Nat) := (lane n w x i).toNat / 2^k

private theorem q_bit {n w x i k j : Nat} :
    (q n w x i k).testBit j = (lane n w x i).getLsbD (k+j) := by
  rw [q, Nat.testBit_div_two_pow, Nat.add_comm]
  rfl

private theorem diffs_spec {n w x y i k : Nat} (hi : i < n) :
    (diffs n w x y).testBit (k*n+i) = false ↔ q n w x i k = q n w y i k := by
  change (tailOr n _ (cut (w*n) (x ^^^ y))).testBit _ = false ↔ _
  rw [testBit_tailOr]
  simp only [testBit_cut_v hi, Nat.testBit_xor]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [q_bit, q_bit]
    by_cases b : k+j < w
    · rw [lane_getLsbD b, lane_getLsbD b]
      have := le_pow_depth w
      simpa [b] using h j (by omega)
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  · intro h j _
    by_cases b : k+j < w
    · rw [← lane_getLsbD b, ← lane_getLsbD b, ← q_bit, ← q_bit, h]
      simp
    · simp [b]

private theorem q_succ {n w x i k : Nat} :
    q n w x i (k+1) = q n w x i k / 2 := by
  simp only [q, Nat.pow_succ, Nat.div_div_eq_div_mul]

private theorem step {n w x y i k : Nat} (hi : i < n) (hk : k < w) :
    q n w y i k ≤ q n w x i k ↔
    (wins n w x y).testBit (k*n+i) = false ∧ q n w y i (k+1) ≤ q n w x i (k+1) := by
  have hd (j : Nat) :
      (diffs n w x y).testBit (j*n+i) =
      decide (q n w x i j ≠ q n w y i j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Ne, ← diffs_spec hi]
    simp
  have hy := q_bit (n := n) (w := w) (x := y) (i := i) (k := k) (j := 0)
  rw [Nat.testBit_zero, Nat.add_zero, lane_getLsbD hk] at hy
  change _ ↔ (y &&& ((diffs n w x y) ^^^ (diffs n w x y >>> n))).testBit _ = false ∧ _
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    show n + (k*n+i) = (k+1)*n+i by rw [Nat.add_mul, Nat.one_mul]; omega,
    hd, hd, q_succ, q_succ, ← hy]
  generalize q n w x i k = a
  generalize q n w y i k = b
  clear hy hd
  grind

theorem lane_ult {n w x y i : Nat} (hi : i < n) :
    lane n 1 (ult n w x y) i = BitVec.ofBool ((lane n w x i).ult (lane n w y i)) := by
  have h (k : Nat) (hk : k ≤ w) : q n w y i 0 ≤ q n w x i 0 ↔
      (∀ j < k, (wins n w x y).testBit (j*n+i) = false) ∧
      q n w y i k ≤ q n w x i k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (by omega), step hi hk]
      grind
  specialize h w (Nat.le_refl _)
  have end_q (z : Nat) : q n w z i w = 0 :=
    Nat.div_eq_of_lt (lane n w z i).isLt
  rw [end_q, end_q, and_iff_left (Nat.le_refl _)] at h
  rw [lane_one_bit, ult]
  apply congrArg
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, ← Bool.not_eq_false, testBit_nonzero hi, ← h]
  simp [q]

end OAI.Tactic.SIMD.Vertical
