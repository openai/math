module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Inner product corresponding to matrix Frobenius norm. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Matrix
open _root_.Matrix

open scoped InnerProductSpace _root_.Matrix.Norms.Frobenius

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

section Inner

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

lemma frobenius_norm_sq (A : Matrix m n E) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

namespace Norms.Frobenius
open scoped _root_.Matrix.Norms

scoped instance : Inner 𝕜 (Matrix m n E) where
  inner A B := ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜

end Norms.Frobenius

-- Ensure instance active here.
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

lemma frobenius_inner (A B : Matrix m n E) :
    ⟪A, B⟫_𝕜 = ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜 := rfl

namespace Norms.Frobenius
open scoped _root_.Matrix.Norms

/-- Warning: for complex E, the real instance from this construction and the one via
restriction of scalars needn't be definitionally equal. -/
scoped instance : InnerProductSpace 𝕜 (Matrix m n E) where
  norm_sq_eq_re_inner x := by
    simp only [frobenius_inner, frobenius_norm_sq, map_sum, inner_self_eq_norm_sq]
  conj_inner_symm x y := by simp only [frobenius_inner, map_sum, inner_conj_symm]
  add_left x y z := by
    simp only [frobenius_inner, Matrix.add_apply, inner_add_left, Finset.sum_add_distrib]
  smul_left x y r := by
    simp only [frobenius_inner, Matrix.smul_apply, inner_smul_left, Finset.mul_sum]

end Norms.Frobenius
end Inner

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

lemma frobenius_inner_eq_trace (A B : Matrix m n 𝕜) :
    ⟪A, B⟫_𝕜 = (B * Aᴴ).trace := by
  simp only [frobenius_inner, RCLike.inner_apply, trace, diag_apply, Matrix.mul_apply,
    conjTranspose_apply, starRingEnd_apply]

lemma frobenius_norm_mul_unitary [DecidableEq n] (A : Matrix m n 𝕜)
    {U : Matrix n n 𝕜} (hU : U ∈ unitary _) : ‖A * U‖ = ‖A‖ := by
  have h : U * Uᴴ = 1 := hU.2
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜),
    frobenius_inner_eq_trace, frobenius_inner_eq_trace, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U, h, Matrix.one_mul]

lemma frobenius_norm_unitary_mul [DecidableEq m]
    {U : Matrix m m 𝕜} (hU : U ∈ unitary _) (A : Matrix m n 𝕜) : ‖U * A‖ = ‖A‖ := by
  rw [← frobenius_norm_conjTranspose, conjTranspose_mul,
    frobenius_norm_mul_unitary _ (show Uᴴ ∈ unitary _ from Unitary.star_mem hU),
    frobenius_norm_conjTranspose]

end OAI.NumberTheory.Langlands.Matrix
