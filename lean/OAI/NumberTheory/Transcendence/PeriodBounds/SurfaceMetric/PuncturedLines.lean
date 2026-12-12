module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree

/-!
# Punctured lines
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Set Filter MeasureTheory TopologicalSpace Metric
open scoped Topology UpperHalfPlane

class Plank : Prop where
  uniform {U : Set ℂ} : IsOpen U → Uᶜ.Nontrivial → ∀ z : ℂ, z ∈ U →
    ∃ f : ℂ → ℂ, f 0 = z ∧ DifferentiableOn ℂ f (ball 0 1) ∧
      ∃ hm : MapsTo f (ball 0 1) U, IsCoveringMap hm.restrict
  line (U : Opens ℂ) : ((U : Set ℂ)ᶜ).Finite → ((U : Set ℂ)ᶜ).Nontrivial →
    ∃ p : ℍ → U, Fleet .hyp p
  schwarz {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {p : ℍ → S} {g} : Model .hyp p → Fits .hyp p g → ∀ (c : Tile S) {z : ℂ} {R : ℝ},
        0 < R → ball z R ⊆ c.source → g.stretch c z ≤ 2 / R
  disk (f : ℂ → ℍ) {z : ℂ} {R : ℝ} :
    (∀ w ∈ ball z R, HolAt f w) →
    ∀ v ∈ ball z (R/2), ∀ w ∈ ball z (R/2), dist (f v) (f w) ≤ 4 / R * dist v w
  area (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {U : Opens ℂ}, ((U : Set ℂ)ᶜ).Finite →
    ((U : Set ℂ)ᶜ).ncard ≤ N → ∀ {p : ℍ → U} {g},
      Model .hyp p → Fits .hyp p g → g.area.real univ ≤ C
  near {U : Opens ℂ} [Nonempty U] {p : ℍ → U} {g} :
    ((U : Set ℂ)ᶜ).Finite → Model .hyp p → Fits .hyp p g → ∀ a : ℂ, a ∉ U →
      ∀ᶠ z in 𝓝[≠] a,
        1/2 ≤ ‖z - a‖ * |Real.log ‖z - a‖| * g.stretch (openTile U) z
  far {U : Opens ℂ} [Nonempty U] {p : ℍ → U} {g} :
    ((U : Set ℂ)ᶜ).Finite → Model .hyp p → Fits .hyp p g →
      ∀ᶠ z in Bornology.cobounded ℂ, 1/2 ≤ ‖z‖ * Real.log ‖z‖ * g.stretch (openTile U) z

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
