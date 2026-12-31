module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.AbsDegree
public import OAI.NumberTheory.Langlands.LocalFieldBase
public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import OAI.Analysis.Langlands.NormedFieldIsometries

import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The p-adics as a local field

Also defines `resAlgebra K` to work over the p-adics on demand
for `p = (resChar K).val`. This is **not** registered as an instance.
When an algebra structure already exists, use it instead (otherwise
there would be two different instances). The lemmas suffice in either
case to identify `algebraMap` with `padicHom`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

variable (p : ℕ) [hp : Fact p.Prime]

instance : LocalFld ℚ_[p] where
  normalized := .inr ⟨inferInstance, ⟨p, hp.out⟩, Padic.norm_p⟩

@[simp] theorem absDegree_padic : absDegree ℚ_[p] = 1 :=
  absDegree_eq_one_of_dense _ (Padic.denseRange_ratCast p)

theorem modulus_padic (x : ℚ_[p]) : modulus ℚ_[p] x = ‖x‖₊ := by
  rw [modulus_apply, absDegree_padic, pow_one]

@[simp] theorem resChar_padic : resChar ℚ_[p] = ⟨p, hp.out⟩ := by
  erw [resChar_eq_iff]
  change ‖(p : ℚ_[p])‖ < 1
  rw [Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

/-- Optional algebra structure. -/
abbrev padicAlgebra [IsUltrametricDist K] (h : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    NormedAlgebra ℚ_[p] K :=
  normedAlgebraOfIsometry _ (isometry_padicHom K h)

/-- Optional algebra structure at the residue characteristic. -/
abbrev resAlgebra [IsUltrametricDist K] :
    NormedAlgebra ℚ_[(resChar K).val] K :=
  padicAlgebra _ K (norm_resChar K)

variable [Algebra ℚ_[p] K] [NormSMulClass ℚ_[p] K]

theorem algebraMap_padic [IsUltrametricDist K] (h : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    algebraMap ℚ_[p] K = padicHom K h :=
  ringHom_eq_of_rat_dense (Padic.denseRange_ratCast p) _ _
    (isometry_algebraMap _ _).continuous (isometry_padicHom K h).continuous

omit [LocalFld K] in
theorem absDegree_eq_padic_finrank :
    absDegree K = Module.finrank ℚ_[p] K := by
  simpa using (absDegree_mul_finrank ℚ_[p] K).symm

end OAI.NumberTheory.Langlands
