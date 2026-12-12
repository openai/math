module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability

/-!
# Semicontinuity for varying targets

Closed-surface cost, §C.7, *Arithmetic estimates*.
Uniform convergence (`LimC`) as in §C ("Strong approximation":
representation of values at every convergent input family).
See also `SweepEstimates` for existence of the centers (`Agrees`) on UL.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open UL

class Cloud.{u,v} : Prop where
  lsc {K : Type u} (U : Ultrafilter K) {X : K → Type v}
      [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
      [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (o : ∀ i, X i) [WSpace (UL U o)] (h : Agrees U o)
      {f : ∀ i, S → X i} {g : S → UL U o}
      (hf : ∀ i, Continuous (f i)) (hg : Continuous g) (lim : LimC f g) :
      cost g ≤ (U.map fun i => cost (f i)).lim

  scaled {K : Type u} (U : Ultrafilter K) {X : K → Type v}
      [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
      [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (r : K → ℝ) [∀ i, Fact (0 < r i)] (o : ∀ i, Zoom (r i) (X i))
      [WSpace (UL U o)] (h : Agrees U o)
      {f : ∀ i, S → X i} {g : S → UL U o}
      (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
      (lim : LimC (fun i => Zoom.mk ∘ f i) g) :
      cost g ≤ (U.map fun i => ENNReal.ofReal (r i ^ 2) * cost (f i)).lim

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
