module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZPath
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Spanning

/-! Coefficients of the associator are in the algebra of MZVs. -/

public section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

variable (E : Type*) [Field E] [Algebra E ℂ]

lemma associator_mem_space (w : List Bool) : associator w ∈ mzvSpace E w.length := by
  rw [associator_kz.space E, ← associator_kz.spanning E]
  exact coeff_mem rfl

lemma associator_mem (w : List Bool) : associator w ∈ mzvAlgebra E := by
  have : mzvSpace E w.length ≤ (mzvAlgebra E).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨s,hs,_,rfl⟩
    exact Algebra.subset_adjoin (s := {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z}) ⟨s,hs,rfl⟩
  exact this (associator_mem_space E w)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
