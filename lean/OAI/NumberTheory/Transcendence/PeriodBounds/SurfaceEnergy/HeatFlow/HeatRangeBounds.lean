module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlowProperties

/-!
# Stride
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

/-- Walk motion and spatial estimates (in the proof of C.25). -/
class WalkStride : Prop where
  estimates (m T : ℝ) : ∃ A : ℝ, 0 < A ∧
    ∀
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (_ : Ready g B ρ)
      (d : Depth S) (_ : d.m = m)
      {f : k.Plane → X} (_ : d.Span g p f)
      {r : ℝ} (_ : r ∈ Ioc 0 1)
      {j : ℕ} (_ : j * r^2 ≤ T)
      (q : k.Plane),
    dist (walk r j f q) (f q) ≤ A * d.bound g (p q) * √(j * r^2) ∧
    ∀ q' : k.Plane, dist q q' ≤ 1 →
      dist (walk r j f q) (walk r j f q') ≤ A * d.bound g (p q) * dist q q'

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
