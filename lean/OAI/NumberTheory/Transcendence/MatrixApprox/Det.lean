module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-! # Determinant and inverse bounds -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {n K : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K} {h : ℝ}

section
variable [NormedCommRing K] [NormMulClass K] [Nontrivial K]

theorem MatSmall.norm_det_le (ha : MatSmall h A) :
    ‖A.det‖ ≤ exp (Fintype.card n * (log (Fintype.card n) + h)) := by
  refine le_trans (Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue
    (norm : K → ℝ)) ha) ?_
  rw [nsmul_eq_mul, Real.exp_nat_mul, Real.exp_add, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.le_exp_log _) _)
  exact_mod_cast Nat.factorial_le_pow _

theorem MatSmall.adjugate (ha : MatSmall h A) (h0 : 0 ≤ h) :
    MatSmall (Fintype.card n * (log (Fintype.card n) + h)) A.adjugate := by
  intro i j
  rw [adjugate_apply]
  apply MatSmall.norm_det_le
  intro k l
  by_cases hk : k = j
  · rw [hk, updateRow_self, Pi.single_apply]
    split
    · have h1 := (IsAbsoluteValue.toAbsoluteValue (norm : K → ℝ)).map_one
      exact le_trans h1.le (Real.one_le_exp h0)
    · simpa only [norm_zero] using Real.exp_nonneg h
  · rw [updateRow_ne hk]
    exact ha k l

end

theorem MatSmall.inv [NormedField K] (ha : MatSmall h A) (h0 : 0 ≤ h) {b : ℝ}
    (hd : exp (-b) ≤ ‖A.det‖) :
    MatSmall (b + Fintype.card n * (log (Fintype.card n) + h)) A⁻¹ := by
  rw [Matrix.inv_def]
  apply (ha.adjugate h0).smul
  rw [Ring.inverse_eq_inv, norm_inv]
  simpa only [one_div, Real.exp_neg, inv_inv] using one_div_le_one_div_of_le (Real.exp_pos _) hd

end OAI.NumberTheory.Transcendence.MatrixApprox
