module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatVariationalFlow

/-!
# Step calibration
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory
open scoped Topology

universe u

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {k : Kind} {p : k.Plane → S}
  {X : Type*} [MetricSpace X]
  (g : ConformalMetric S) (B : Form X) (ρ : deck p →* (X ≃ᵢ X))

/-- Calibration of a step at a square field. -/
structure Win (f : k.Plane → X) (τ : ℝ) (y : k.Plane → X) : Prop where
  test : Test g B ρ y
  strong (z : k.Plane → X) (hz : Square g ρ z) :
    objective g B ρ f τ y + ENNReal.ofReal (d₂ g p y z ^ 2 / (2 * τ)) ≤
      objective g B ρ f τ z
  small {ε : ℝ} (he : 0 < ε) :
    ∃ r, objective g B ρ f τ y < r ∧
      ∀ z, Square g ρ z → objective g B ρ f τ z < r → d₂ g p y z < ε

structure StepScaling (f : k.Plane → X) (τ : ℝ) : Prop where
  step :
    ∃ y, Prox g B ρ f τ y ∧
      ∀ z, Prox g B ρ f τ z → Win g B ρ f τ z ∧ d₂ g p z y = 0
  grid (hf : Test g B ρ f) {x : ℕ → k.Plane → X} (hx : Euler g B ρ f τ x) :
    (∀ n, Test g B ρ (x n)) ∧ Antitone (fun n => price g B ρ (x n)) ∧
    ∀ i, d₂ g p (x i) f ^ 2 ≤ (2 * price g B ρ f) * (i * τ)

end

class CalibrationLaws : Prop where
  facts
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      {f : k.Plane → X} (hf : Square g ρ f) {τ : ℝ} (hτ : 0 < τ) :
    StepScaling g B ρ f τ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
