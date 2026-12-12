module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.VaryingTargets

/-!
# Closed LSC
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory
open scoped NNReal

open Filter
open scoped Topology
universe u v

variable {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
  {U : Ultrafilter κ} {o : ∀ i, X i}
  {S : Type} [TopologicalSpace S] [CompactSpace S]
  {A : ∀ i, S → X i} {f : S → UL U o}

variable [∀ i, WSpace (X i)] [∀ i, Space (X i)] [∀ i, CompleteSpace (X i)]
  [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)] [WSpace (UL U o)]
  [ChartedSpace ℂ S] [IsSurface S]

open scoped ENNReal

lemma cost_lsc [SweepEstimates.{u,v}] (hu : Agrees U o)
    (hA : ∀ᶠ i in U, Continuous (A i)) (hf : Continuous f) (h : UL.LimC A f)
    {r : ℝ≥0∞} (hr : r < cost f) :
    ∀ᶠ i in U, r < cost (A i) := by
  classical
  let B (i : κ) : S → X i := if Continuous (A i) then A i else fun _ => o i
  have e : ∀ᶠ i in U, A i = B i := hA.mono fun _ hi => (ite_eq_left hi).symm
  have l : UL.LimC B f := fun _ _ hl => (h hl).congr (e.mono fun _ hi => congrFun hi _)
  have c (i) : Continuous (B i) := by unfold B; split; assumption; exact continuous_const
  have t : Tendsto (fun i => cost (B i)) U (𝓝 (U.map fun i => cost (B i)).lim) :=
    Ultrafilter.le_nhds_lim _
  filter_upwards [e,t.eventually_const_lt (hr.trans_le (FieldRecovery.cloud U o hu c hf l))] with i hi hj
  rwa [hi]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
