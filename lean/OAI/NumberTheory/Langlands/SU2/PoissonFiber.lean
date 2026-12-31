module

public import OAI.NumberTheory.Langlands.PoissonPush
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Fibre-constant Poisson integrals
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace SU2

open MeasureTheory.Langlands

open _root_.MeasureTheory Function
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]

lemma poissonFiber {σ : SU2 →ₜ* G} (h : Surjective σ) {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    {f : SU2 → ℝ≥0∞} (hf : Measurable f) (hc : ∀ x y, σ x = σ y → f x = f y) :
    ∫⁻ x, f x ∂poissonMeasure r =
      ∫⁻ x, ENNReal.ofReal (poissonPush σ r (σ x)) * f x ∂haarProb SU2 := by
  borelize G
  let g := f ∘ invFun σ
  have e : f = g ∘ σ := funext fun x => hc _ _ (rightInverse_invFun h _).symm
  have m := (map_continuous σ).measurable
  have mg : Measurable g := (m.measurable_comp_iff_of_surjective h).mp (e ▸ hf)
  have d := (measurable_poissonPush h r).ennreal_ofReal
  rw [e,Function.comp_def,← lintegral_map mg m,map_poissonMeasure h hr,
    lintegral_withDensity_eq_lintegral_mul _ d mg]
  exact ((haarProb_preserving σ h).lintegral_comp (d.mul mg)).symm

end OAI.NumberTheory.Langlands.SU2
