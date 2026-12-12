module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuity

/-!
# Coarse terms converge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open UL

universe u v

structure CoarseConvergence : Prop where
  pass {K : Type u} (U : Ultrafilter K) {X : K → Type v}
      [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
      [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      (o : ∀ i, X i) [WSpace (UL U o)] (h : Agrees U o)
      {f : ∀ i, S → X i} {g : S → UL U o}
      (hf : ∀ i, Continuous (f i)) (hg : Continuous g) (lim : LimC f g) :
    (∀ s : Set S, Tendsto (fun i => diam ((f i) '' s)) U (𝓝 (diam (g '' s)))) ∧
    (∀ {ι : Type} [Finite ι] (P : ι → Port S), Legal P →
      Tendsto (fun i => fee P (sample P (f i))) U (𝓝 (fee P (sample P g))))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
