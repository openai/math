module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlow

/-!
# Assembly interface for field-space estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter
open scoped ENNReal unitInterval Topology

universe u

class Window : Prop where
  integrable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {p : T → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] {ρ : deck p →* (X ≃ᵢ X)}
      (hc : Coast g p) ⦃f h : T → X⦄ (hf : Admissible g ρ f) (hh : Admissible g ρ h) :
    Integrable (fun x => gap p f h x ^ 2) g.area
  chord_adm {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {p : T → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [Space X] {ρ : deck p →* (X ≃ᵢ X)}
      (hc : Coast g p) ⦃f h : T → X⦄ (hf : Admissible g ρ f) (hh : Admissible g ρ h) (t : I) :
    Admissible g ρ (fun x => chord (f x) (h x) t)
  test_of_approx {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] {ρ : deck p →* (X ≃ᵢ X)} {B : Form X}
      (hp : Fleet k p) (hg : Fits k p g)
      {f : ℕ → k.Plane → X} (hf : ∀ i, Admissible g ρ (f i))
      {h : k.Plane → X} (hh : TendstoUniformly f h atTop)
      {b : ℝ≥0∞} (hb : Tendsto (fun i => B.bill p (f i) univ) atTop (𝓝 b)) (hfin : b < ∞) :
    Test g B ρ h ∧ relax g B ρ h ≤ b

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
