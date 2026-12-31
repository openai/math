module

public import OAI.NumberTheory.Langlands.ArtinInduction
public import OAI.NumberTheory.Langlands.Param.ProfiniteBrauer
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.ParamInd

public section

namespace OAI.NumberTheory.Langlands.Param

open Langlands

variable {F : Type} [Field F] [NumberField F]

theorem galBrauer [FiniteBrauer.{0}] (Q : Param (AbsGal F) → Prop)
    (hz : Q 0)
    (ha : ∀ A B, Q B → (Q (A + B) ↔ Q A))
    (hi : ∀ {E : Type} [Field E] [NumberField E] (f : ClosureHom F E) (χ : AbsGal E →ₜ* ℂˣ),
      Q ((lineUnit χ).ind f.galMap)) :
    ∀ P, Q P := by
  refine profiniteBrauer Q hz ha ?_
  intro H h
  obtain ⟨E,_,f,hf,he⟩ := ClosureHom.exists_range (K := F) ⟨H,h⟩
  change f.range = H at he
  subst H
  intro χ
  let := f.base.toAlgebra
  have : Module.Finite F E := hf
  have := NumberField.of_module_finite F E
  let b := f.galMap.codRestrict f.range (fun x ↦ ⟨x,rfl⟩)
  rw [← comp_id (ind _ _),
    ind_restrict _ (a := b) (goodInd_subtype _ h) f.goodInd_galMap 1]
  · exact hi f (χ.comp b)
  · intro x; rw [one_mul, mul_one]; rfl
  · intro z
    exact ⟨z,1,by simp⟩
  · rintro t ⟨_,x,rfl⟩ e
    rw [mul_one, one_mul] at e
    exact ⟨x,e.symm,rfl⟩

end OAI.NumberTheory.Langlands.Param
