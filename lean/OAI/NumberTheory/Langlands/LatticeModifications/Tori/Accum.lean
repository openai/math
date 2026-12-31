module

public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Products over oriented integer intervals -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori
open Finset

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- The product of `f` on `[0,n)`, or the inverse product on `[n,0)` for negative `n`. -/
@[to_additive osum /-- The sum of `f` on `[0,n)`, or the negative sum for reversed endpoints. -/]
def oprod (f : ℤ → G) (n : ℤ) : G :=
  (∏ i ∈ Ico 0 n, f i) / (∏ i ∈ Ico n 0, f i)

@[to_additive (attr := simp) osum_zero]
theorem oprod_zero (f : ℤ → G) : oprod f 0 = 1 := by
  simp [oprod]

@[to_additive osum_nonneg]
theorem oprod_nonneg (f : ℤ → G) {n : ℤ} (hn : 0 ≤ n) : oprod f n = ∏ i ∈ Ico 0 n, f i := by
  simp [oprod, hn]

@[to_additive osum_nonpos]
theorem oprod_nonpos (f : ℤ → G) {n : ℤ} (hn : n ≤ 0) : oprod f n = (∏ i ∈ Ico n 0, f i)⁻¹ := by
  simp [oprod, hn]

@[to_additive osum_add_one]
theorem oprod_add_one (f : ℤ → G) (n : ℤ) : oprod f (n + 1) = oprod f n * f n := by
  rcases le_or_gt 0 n with hn|hn
  · rw [oprod_nonneg f (by omega), oprod_nonneg f hn,
      show Ico 0 (n+1) = insert n (Ico 0 n) by ext; simp; omega,
      prod_insert (by simp), mul_comm]
  · rw [oprod_nonpos f (by omega), oprod_nonpos f hn.le,
      show Ico n 0 = insert n (Ico (n+1) 0) by ext; simp; omega,
      prod_insert (by simp), mul_inv_rev, inv_mul_cancel_right]

/-- Two-sided `ℤ` induction, propagating iff. -/
@[elab_as_elim]
theorem int_ind {P : ℤ → Prop} (zero : P 0) (succ : ∀ i, P (i+1) ↔ P i) (n : ℤ) : P n := by
  induction n using Int.inductionOn' (b := 0) with
  | zero => exact zero
  | succ i hi ih => rwa [succ]
  | pred i hi ih => rwa [←succ, sub_add_cancel]

@[to_additive osum_add]
theorem oprod_add (f : ℤ → G) (n m : ℤ) :
    oprod f (n+m) = oprod f n * oprod (fun i => f (n+i)) m := by
  induction m using int_ind with
  | zero => simp
  | succ i => rw [←add_assoc, oprod_add_one, oprod_add_one, ←mul_assoc, mul_left_inj]

@[to_additive map_osum]
theorem map_oprod (f : ℤ → G) (φ : G →* H) (n : ℤ) :
    φ (oprod f n) = oprod (fun i => φ (f i)) n := by
  simp [oprod, map_prod]

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
