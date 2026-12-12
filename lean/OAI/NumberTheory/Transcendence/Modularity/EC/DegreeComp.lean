module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Degree
import OAI.NumberTheory.Transcendence.Geo.Scheme.RankComp

/-! # Degree under composition -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.EC.Hom

variable {R : Type} [CommRing R] {E F G : EC R} {d₁ d₂ : ℕ}

lemma HasDegree.comp {f : E.Hom F} {g : F.Hom G}
    (hg : g.HasDegree d₂) (hf : f.HasDegree d₁) :
    (g.comp f).HasDegree (d₂ * d₁) := by
  obtain rfl | h₁ := eq_or_ne d₁ 0
  · rw [hasDegree_zero.mp hf, mul_zero, comp_zero]
    exact zero_hasDegree
  obtain rfl | h₂ := eq_or_ne d₂ 0
  · rw [hasDegree_zero.mp hg, zero_mul, zero_comp]
    exact zero_hasDegree
  obtain ⟨_,_,r₁⟩ := (hasDegree_of_ne_zero h₁).mp hf
  obtain ⟨_,_,r₂⟩ := (hasDegree_of_ne_zero h₂).mp hg
  rw [hasDegree_of_ne_zero (mul_ne_zero h₂ h₁), comp_mor, SFT.comp_hom]
  refine ⟨inferInstance, inferInstance, fun z => ?_⟩
  rw [Scheme.Hom.finrank_comp _ _ _ (fun y _ => r₁ y), r₂]

end OAI.NumberTheory.Transcendence.Modularity.EC.Hom
