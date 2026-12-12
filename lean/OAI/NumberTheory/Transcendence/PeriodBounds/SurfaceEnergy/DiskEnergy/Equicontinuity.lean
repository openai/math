module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability

/-! # Equicontinuity API (*Arithmetic estimates*, §C6) -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

open UL

/-- Equicontinuous along a filter. -/
def Quiet {ι : Type*} (l : Filter ι) {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {K : Type*} [TopologicalSpace K] (f : ∀ i, K → X i) : Prop :=
  ∀ x : K, ∀ ε : ℝ, 0 < ε → ∃ s ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ s, dist (f i y) (f i x) < ε

class EquicontinuousFillings.{u,v} : Prop where
  quiet {ι : Type u} (U : Ultrafilter ι)
    {X : ι → Type v} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] {f : ∀ i, C(Circle, X i)}
    (hf : Quiet U (fun i => f i)) :
    Quiet U (fun i => (closedBall 0 1).domRestrict (CAT.fill (f i))) ∧
    ∀ o : ∀ i, X i, Near U (fun i => f i 1) o → ∃ b : C(Circle, UL U o),
      LimC (fun i => f i) b

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
