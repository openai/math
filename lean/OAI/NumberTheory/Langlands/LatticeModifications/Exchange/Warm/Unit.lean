module

public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Reduction to the unit spectator

Length-bounded additive quantities insensitive to insertion of
a length-one battery are proportional to length, provided arbitrary
nonnegative real lengths occur.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm

open scoped Ac

variable {S : Ac} [Tensor S] [Abel S] [Measured S] [TensorMeasured S] [AllLengths S]
  {f : S → ℝ} {C : ℝ}

theorem reduce (iso : ∀ {X Y}, IsoA X Y → f X = f Y)
    (add : ∀ X Y, f (bip X Y) = f X + f Y)
    (insert : ∀ B X, len S B = 1 → f (B ⊗ₒ X) = f X)
    (bound : ∀ X, |f X| ≤ C * len S X)
    (X : S) :
    f X = len S X * f (tUnit S) := by
  have zero Y (h : len S Y = 0) : f Y = 0 := by simpa [h] using bound Y
  have eq Y Z (h : len S Y = len S Z) : f Y = f Z := by
    by_cases e : len S Z = 0
    · rw [zero Z e, zero Y (h.trans e)]
    obtain ⟨U,u⟩ := AllLengths.exists_len (C := S) _
      (inv_nonneg.mpr ((len S).nonneg Z))
    rw [← insert (Z ⊗ₒ U) Y (by simp [u,e]),
      ← insert (U ⊗ₒ Y) Z (by simp [u,h,e])]
    exact iso ((tAssoc ..).trans (tBraid ..))
  have pow (Y : S) (n : ℕ) : ∃ Z : S, len S Z = n * len S Y ∧ f Z = n * f Y := by
    induction n with
    | zero =>
      obtain ⟨Z,z⟩ := AllLengths.exists_len (C := S) 0 le_rfl
      exact ⟨Z, by simp [z, zero Z z]⟩
    | succ n ih =>
      obtain ⟨Z,z,v⟩ := ih
      exact ⟨bip Z Y, by simp [z, v, add, add_mul]⟩
  have unit : |f (tUnit S)| ≤ C := by simpa using bound (tUnit S)
  have nonneg : 0 ≤ C := (abs_nonneg _).trans unit
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C / |f X - len S X * f (tUnit S)|)
  have gt := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mp hn
  apply gt.not_ge
  obtain ⟨Y,y,a⟩ := pow X n
  let m := ⌊len S Y⌋₊
  obtain ⟨Z,z,b⟩ := pow (tUnit S) m
  rw [len_tUnit, mul_one] at z
  obtain ⟨U,u⟩ := AllLengths.exists_len (C := S) (len S Y - m)
    (sub_nonneg.mpr (Nat.floor_le ((len S).nonneg Y)))
  have eql : n * f X = m * f (tUnit S) + f U := by
    rw [← a, ← b, ← add]
    exact eq _ _ (by rw [Length.bip, z, u, add_sub_cancel])
  rw [← abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n), ← abs_mul, mul_sub, eql,
    ← mul_assoc, ← y]
  have val : len S Y = m + len S U := by rw [u, add_sub_cancel]
  have lt : len S U ≤ 1 := by
    have t : len S Y < m + (1 : ℝ) := Nat.lt_floor_add_one _
    rw [val] at t
    exact (lt_of_add_lt_add_left t).le
  rw [val, add_mul, add_sub_add_left_eq_sub, two_mul]
  refine (abs_sub ..).trans (add_le_add ((bound U).trans ?_) ?_)
  · simpa using mul_le_mul_of_nonneg_left lt nonneg
  · rw [abs_mul, abs_of_nonneg ((len S).nonneg U)]
    simpa using mul_le_mul lt unit (abs_nonneg _) zero_le_one

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm
