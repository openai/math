module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces

/-!
# Level-four modular curve as a punctured affine line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace
open scoped UpperHalfPlane MatrixGroups

/-- A uniformization identifying the level-four modular curve with a punctured affine line. -/
structure LevelFourModel where
  line : Opens ℂ
  finite : ((line : Set ℂ)ᶜ).Finite
  ncard : ((line : Set ℂ)ᶜ).ncard = 5
  p : ℍ → line
  fleet : Fleet .hyp p
  d : deck p ≃* CongruenceSubgroup.Gamma 4
  action (γ : deck p) (z : ℍ) : γ.val z = (d γ).val • z
  fiber (z w : ℍ) : p z = p w ↔ ∃ γ : CongruenceSubgroup.Gamma 4, γ.val • z = w
  parabolic : ∃ γ, (d γ).val = ModularGroup.T ^ 4

class Rudder : Prop where
  model : Nonempty LevelFourModel

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
