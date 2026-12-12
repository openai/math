module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.InterpolationError

/-!
# Disk error through the rim

Strengthened DiskErrorBound approximation (adapted from DiskErrorBound);
hedge for “on each compact subdisk”.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

class BoundaryError.{u,v} : Prop where
  approx
    {K : Type u} {l : Filter K} {k : K → ℝ} (hk : Tendsto k l atTop)
    {X : K → Type v} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
    {B : ∀ i, Form (X i)} {b : K → ℝ} {f : ∀ i, ℂ → X i} {u : ∀ i, C(Circle, X i)} {c : ℝ}
    (hp : ∀ᶠ i in l, DiskData (B i) (b i) (f i) (u i) (Real.exp (c * k i)))
    (hJ : Tendsto (fun i => k i * rescaledCost (B i) (b i) (f i)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ closedBall 0 1, dist (f i z) (CAT.fill (u i) z) / b i ≤ ε

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
