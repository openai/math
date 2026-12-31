module

public import OAI.NumberTheory.Langlands.Param.Composite
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-! Composition with tensor product representation. -/

public section

namespace OAI.NumberTheory.Langlands.Param

lemma std_isContinuous (m : ℕ) : (std m).IsContinuous := by
  intro (x : Fin m → ℂ) (f : (Fin m → ℂ) →ₗ[ℂ] ℂ)
  change Continuous (fun g : CGL m ↦ f (g.val.mulVec x))
  exact f.continuous_of_finiteDimensional.comp
    (Units.continuous_val.matrix_mulVec continuous_const)

variable {J G : Type*}

lemma piStd_isContinuous (n : J → ℕ) (j : J) : (piStd n j).IsContinuous :=
  (std_isContinuous _).comp _ (continuous_apply _)

variable [Group G] [TopologicalSpace G] {n : J → ℕ} {P : J → Param G} {Q : Param G}

lemma IsComposite.tensor {i j : J}
    (h : IsComposite ((piStd n i).tensor (piStd n j)) P Q) : Q = P i * P j := by
  obtain ⟨f, hf, hi⟩ := h
  rw [FRep.comp_tensor] at hi
  apply Param.ext
  rw [char_mul, ← char_rep Q, hi.char, FRep.char_tensor, ← (hf i).char, ← (hf j).char,
    char_rep, char_rep]

end OAI.NumberTheory.Langlands.Param
