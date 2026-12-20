module
public import OAI.NumberTheory.RankCircuits.Marker.Linear
public import OAI.NumberTheory.RankCircuits.SPD.Basic
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.HPerm
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Matrix

variable {I : Obj} [HIdx I]

variable (x y : I ⟶ᵢ ℝˢ)

/-- Dilation with logarithmic-square parameters. -/
@[internal] def dil : HGL I ℝ :=
  ★ᵢ[I]((SPD.diagE fun i => x i / 2).gl)

@[internal] def htotal : ℝˢ := ★ᵢ[I](∑ i, x i)

@[simp] theorem htotal_zero : htotal (0 : I ⟶ᵢ ℝˢ) = 0 := by standardize; simp
theorem htotal_add : htotal (x+y) = htotal x + htotal y := by standardize; simp [Finset.sum_add_distrib]
@[simp] theorem htotal_neg : htotal (-x) = -(htotal x) := by standardize; simp

open Classical in
theorem dil_entry (i j : I) :
    hm (dil x) i j = if i = j then hexp (x i / 2) else 0 := by
  standardize
  change diagonal _ i j = _
  by_cases h : i = j <;> simp [h]

theorem dil_det : hdet (hm (dil x)) = hexp (htotal x / 2) := by
  standardize
  change (diagonal _).det = _
  rw [det_diagonal,← Real.exp_sum, ← Finset.sum_div]
  rfl

theorem dil_mulVec (i : I) :
    hmvec (hm (dil x)) y i = hexp (x i / 2) * y i := by
  standardize; exact mulVec_diagonal ..

theorem dil_add : dil (x+y) = dil x * dil y := by
  standardize
  rw [← SPD.gl_diagE_add]
  simp [add_div,Pi.add_def]

@[simp] theorem dil_zero : dil (0 : I ⟶ᵢ ℝˢ) = 1 := by
  apply mul_left_cancel (a := dil (0 : I ⟶ᵢ ℝˢ))
  rw [mul_one,← dil_add, add_zero]

@[simp] theorem dil_neg : dil (-x) = (dil x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← dil_add,add_neg_cancel,dil_zero])

theorem dil_off (p : IPred I) (h : ∀ i, i ∉ p → x i = 0) :
    FixedOff p (dil x) := by
  intro i j hij
  rw [dil_entry,hm_one_apply]
  split
  · subst j
    rw [h i (or_self_iff.mp hij),zero_div]
    standardize; exact Real.exp_zero
  · rfl

/-- Matrix permuting coordinates forward. -/
@[internal] def reorder (r : HPerm I) : HGL I ℝ :=
  ★ᵢ[I](permMatrixHom.toHomUnits r)

variable (r : HPerm I)

theorem reorder_turn : Turn (reorder r) := by
  standardize
  change (Equiv.Perm.permMatrix ℝ _)ᵀ = _
  exact transpose_permMatrix ..

open Classical in
theorem reorder_entry (i j : I) :
    hm (reorder r) i j = if i = r j then 1 else 0 := by
  standardize
  change Equiv.Perm.permMatrix ℝ r.symm i j = _
  by_cases h : i = r j <;> simp [h,r.symm_apply_eq]

theorem reorder_apply (i : I) :
    hmvec (hm (reorder r)) x i = x (r⁻¹ i) := by
  standardize
  change (_root_.Matrix.mulVec (Equiv.Perm.permMatrix ℝ _) x) i = _
  rw [permMatrix_mulVec]; rfl

open Classical in
theorem reorder_off (p : IPred I) (h : ∀ i, i ∉ p → r i = i) :
    FixedOff p (reorder r) := by
  intro i j hij
  rw [reorder_entry,hm_one_apply]
  rcases hij with hi | hj
  · have : i = r j ↔ i = j := by
      have hi' := h i hi
      standardize with hi'
      exact (show i = r j ↔ r i = r j by rw [hi']).trans r.injective.eq_iff
    exact if_congr this rfl rfl
  · rw [h j hj]

theorem reorder_total : htotal (hmvec (hm (reorder r)) x) = htotal x := by
  standardize
  change ∑ i, (_root_.Matrix.mulVec (Equiv.Perm.permMatrix ℝ _) x) i = _
  rw [permMatrix_mulVec]
  exact r.symm.sum_comp x

theorem reorder_dil :
    reorder r * dil x = dil (hmvec (hm (reorder r)) x) * reorder r := by
  standardize
  apply Units.ext
  change Equiv.Perm.permMatrix ℝ r.symm * diagonal _ =
    diagonal (fun i => Real.exp (((Equiv.Perm.permMatrix ℝ r.symm) *ᵥ x) i / 2)) *
      Equiv.Perm.permMatrix ℝ r.symm
  ext i j
  rw [mul_diagonal,diagonal_mul,permMatrix_mulVec]
  by_cases h : i = r j <;> simp [h, r.symm_apply_eq]

end OAI.NumberTheory.RankCircuits.NSA
