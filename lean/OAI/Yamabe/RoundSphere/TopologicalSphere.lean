module

public import OAI.Yamabe.FourSphere
public import Mathlib.Analysis.Convex.Contractible

namespace OAI

@[expose] public section

set_option autoImplicit false
namespace Yamabe.RoundSphere

/-- Homeomorphic to the four-sphere. -/
def TopologicalSphere (X : Type) [TopologicalSpace X] : Prop :=
  Nonempty (X ≃ₜ Yamabe.Sphere4)

variable {X : Type} [TopologicalSpace X]

/-- Removing any point leaves a contractible space. -/
theorem TopologicalSphere.puncture (h : TopologicalSphere X) (x : X) :
    ContractibleSpace ↥(({x} : Set X)ᶜ) := by
  obtain ⟨e⟩ := h
  let e₁ : ↥(({x} : Set X)ᶜ) ≃ₜ ↥(({e x} : Set Yamabe.Sphere4)ᶜ) :=
    e.subtype (fun y => not_congr e.injective.eq_iff.symm)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4+1))) = 4+1) := ⟨by simp⟩
  have e₂ := (stereographic' 4 (e x)).toHomeomorphSourceTarget
  rw [stereographic'_source, stereographic'_target] at e₂
  exact (e₁.trans (e₂.trans (Homeomorph.Set.univ _))).contractibleSpace

theorem TopologicalSphere.nontrivial (h : TopologicalSphere X) : Nontrivial X := by
  obtain ⟨x⟩ : Nonempty X := by
    obtain ⟨e⟩ := h
    exact (show Nonempty Yamabe.Sphere4 from
      (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype).map e.symm
  have := h.puncture x
  obtain ⟨y⟩ := (inferInstance : Nonempty ↥(({x} : Set X)ᶜ))
  exact ⟨y, x, y.property⟩

end Yamabe.RoundSphere

end

end OAI
