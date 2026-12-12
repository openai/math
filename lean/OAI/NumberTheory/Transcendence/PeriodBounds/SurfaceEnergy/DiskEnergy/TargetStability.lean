module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Equicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryRates

/-!
# Stability of targets

Statement on passing to convex subspaces, rescaling, taking ultralimits.
See also Pools (directed completions). Always the universal version.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

open UL

/-- Our target hypotheses (the structures chosen; the rest asserted). -/
def FillingTarget (X : Type*) [MetricSpace X] [WSpace X] [Space X] : Prop :=
  Nonempty X ∧ CompleteSpace X ∧ DiskSpace X ∧ PureSpace X

/-- Passage to closed convex subspaces, projection comparison. -/
structure Floats (X : Type*) [MetricSpace X] [WSpace X] [Space X]
    {s : Set X} (hv : Geoconvex s) (hw : WClosed s) : Prop where
  target :
    letI := hw.space
    letI := hv.space
    FillingTarget s ∧ WMap (Subtype.val : s → X)
  nearest : Continuous (project s) ∧ ∀ x y,
    y = project s x ↔ y ∈ s ∧ ∀ z ∈ s, dist x y ≤ dist x z
  dist_subharmonic {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {f : S → X} {d : Set S} (hf : WeakHarmonic f d) :
    SH (fun z => dist (f z) (project s (f z))) d

/-- Finer UL estimates for holes. -/
structure CollarUltralimit {ι : Type*} (U : Ultrafilter ι) {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    [∀ i, Nonempty (X i)] {o : ∀ i, X i} [WSpace (UL U o)]
    {J : Type} (P : J → Port S)
    (a : ∀ i, J → X i) (b : J → UL U o) : Prop where
  quiet {f : ∀ i, S → X i} (hf : ∀ i, Filled P (a i) (f i)) : Quiet U f
  boundarySpeed_limit (j : J) {y : ι → Circle} {z} (hy : Tendsto y U (𝓝 z)) :
    Tendsto (fun i => rpm P (a i) j (y i)) U (𝓝 (rpm P b j z))
  boundaryRate_limit (j : J) : Tendsto (fun i => boundaryRate P (a i) j) U (𝓝 (boundaryRate P b j))

structure TargetStability.{u,v} : Prop where
  rise : SweepEstimates.{u,v}
  quiet : EquicontinuousFillings.{u,v}
  frostline {ι : Type u} (U : Ultrafilter ι) {X : ι → Type v}
    [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    [∀ i, Nonempty (X i)] [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)]
    {o : ∀ i, X i} [WSpace (UL U o)] (h : Agrees U o)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {J : Type} [Finite J] {P : J → Port S} (hp : Legal P)
    {a : ∀ i, J → X i} {b : J → UL U o} (ha : ∀ j, Lim (fun i => a i j) (b j)) :
    CollarUltralimit U P a b
  real : FillingTarget ℝ
  zoom {X : Type v} [MetricSpace X] [WSpace X] [Space X]
    (h : FillingTarget X) (c : ℝ) [Fact (0 < c)] :
    FillingTarget (Zoom c X) ∧
    (∀ x y : Zoom c X, dist x y = c * dist x.val y.val) ∧
    WMap (Zoom.val : Zoom c X → X) ∧ WMap (Zoom.mk : X → Zoom c X)
  floats {X : Type v} [MetricSpace X] [WSpace X] [Space X] (h : FillingTarget X)
    {s : Set X} (hc : IsClosed s) (hv : Geoconvex s) (hw : WClosed s) (hn : s.Nonempty) :
    Floats X hv hw
  spring : Spring.{u,v}
  line {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y] (k : FillingTarget Y)
    {e : ℝ → Y} (he : Isometry e) :
    WMap e
  range {X : Type u} [MetricSpace X] [WSpace X] [Space X] (h : FillingTarget X)
    {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y] (k : FillingTarget Y)
    {e : X → Y} (he : Isometry e) (hw : WMap e) :
    IsClosed (Set.range e) ∧ Geoconvex (Set.range e) ∧ WClosed (Set.range e)
  commute {X : Type u} [MetricSpace X] [WSpace X]
    {Y : Type v} [MetricSpace Y] [WSpace Y]
    {e : X → Y} (hw : WMap e)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {J : Type} {P : J → Port S} {a : J → X} {f : S → X} (hf : Filled P a f) :
    Filled P (e ∘ a) (e ∘ f)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
