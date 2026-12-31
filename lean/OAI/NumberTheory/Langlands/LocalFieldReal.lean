module

public import OAI.NumberTheory.Langlands.AbsDegree
public import OAI.NumberTheory.Langlands.LocalFieldBase
public import OAI.Analysis.Langlands.NormedFieldIsometries
public import Mathlib.Analysis.Complex.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Real and complex numbers as local fields -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

instance : IsArch ℝ where
  norm_nat _ := by simp

instance : LocalFld ℝ where
  normalized := .inl inferInstance

instance : IsArch ℂ where
  norm_nat _ := by simp

instance : LocalFld ℂ where
  normalized := .inl inferInstance

@[simp] theorem absDegree_real : absDegree ℝ = 1 :=
  absDegree_eq_one_of_dense _ Rat.denseRange_cast

@[simp] theorem absDegree_complex : absDegree ℂ = 2 := by
  simpa [Complex.finrank_real_complex] using (absDegree_mul_finrank ℝ ℂ).symm

theorem modulus_real (x : ℝ) : modulus ℝ x = ‖x‖₊ := by
  rw [modulus_apply, absDegree_real, pow_one]

theorem modulus_complex (x : ℂ) : modulus ℂ x = ‖x‖₊ ^ 2 := by
  rw [modulus_apply, absDegree_complex]

variable (K : Type) [NontriviallyNormedField K]

/-- Optional algebra structure; don't install when an algebra structure
is already available. -/
abbrev archAlgebra [CharZero K] [CompleteSpace K] [IsArch K] :
    NormedAlgebra ℝ K :=
  normedAlgebraOfIsometry _ (isometry_realHom K)

variable [Algebra ℝ K] [NormSMulClass ℝ K]

theorem algebraMap_real [CharZero K] [CompleteSpace K] [IsArch K] :
    algebraMap ℝ K = realHom K :=
  ringHom_eq_of_rat_dense Rat.denseRange_cast _ _
    (isometry_algebraMap _ _).continuous (isometry_realHom K).continuous

theorem absDegree_eq_real_finrank :
    absDegree K = Module.finrank ℝ K := by
  simpa using (absDegree_mul_finrank ℝ K).symm

end OAI.NumberTheory.Langlands
