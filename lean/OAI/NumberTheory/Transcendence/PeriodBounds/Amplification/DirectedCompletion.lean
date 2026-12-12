module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.DirectedIsometries
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling

/-!
# Completion of a directed union of pure spaces

*Arithmetic estimates* §C.6, directed clause. Such completions are pure spaces; thus one
can iterate. Includes identifying W-disks and fillings (and fees) on
the completion as limits from stages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply

open OAI.NumberTheory.Transcendence.Schanuel CAT SurfaceMetric SurfaceEnergy

universe i u v

/-- Properties on the completion with its W-structure. -/
structure PoolLimits {ι : Type*} [Preorder ι]
    {X : ι → Type*} [∀ j, MetricSpace (X j)] [∀ j, WSpace (X j)] [∀ j, Space (X j)]
    {Y : Type*} [MetricSpace Y] [WSpace Y] [Space Y]
    {F : Flight X} (P : F.Port Y) : Prop where
  disk : DiskSpace Y
  pure : PureSpace Y
  circle_dense (f : C(Circle,Y)) {ε : ℝ} (h : 0 < ε) :
    ∃ (j : ι) (g : C(Circle,X j)), ∀ z, dist (f z) (P j (g z)) < ε
  disk_compare (f : C(Circle,Y)) (j : ι) (g : C(Circle,X j))
    {d : ℝ} (h : ∀ z, dist (f z) (P j (g z)) ≤ d) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, dist (CAT.fill f z) (P j (CAT.fill g z)) ≤ d
  tuple_dense {k : Type} [Finite k] (a : k → Y) {ε : ℝ} (h : 0 < ε) :
    ∃ (j : ι) (b : k → X j), ∀ l, dist (a l) (P j (b l)) < ε
  hole_compare
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {k : Type} [Finite k] {p : k → Port S} (hp : Legal p)
    (a : k → Y) (j : ι) (b : k → X j) {d : ℝ}
    (h : ∀ l, dist (a l) (P j (b l)) ≤ d)
    (f : S → Y) (g : S → X j) (hf : Filled p a f) (hg : Filled p b g) :
    ∀ z ∈ bay p, dist (f z) (P j (g z)) ≤ d
  fee_convergence
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {k : Type} [Finite k] {p : k → Port S} (hp : Legal p) (a : k → Y)
    {ε : ℝ} (h : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (j : ι) (b : k → X j),
      (∀ l, dist (a l) (P j (b l)) < δ) → dist (fee p a) (fee p b) < ε

/-- Directed completion principle. -/
class Pools : Prop where
  create
    {ι : Type i} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {X : ι → Type u} [∀ j, MetricSpace (X j)] [∀ j, Space (X j)] [∀ j, WSpace (X j)]
    [∀ j, Nonempty (X j)]
    {Y : Type v} [MetricSpace Y] [CompleteSpace Y]
    {F : Flight X} (P : F.Port Y) (hw : F.W) :
    Nonempty Y ∧ Space Y ∧ ∃ _ : WSpace Y, ∀ j, WMap (P j)
  limits
    {ι : Type i} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {X : ι → Type u} [∀ j, MetricSpace (X j)] [∀ j, Space (X j)] [∀ j, WSpace (X j)]
    [∀ j, Nonempty (X j)] [∀ j, CompleteSpace (X j)]
    [∀ j, DiskSpace (X j)] [∀ j, PureSpace (X j)]
    {Y : Type v} [MetricSpace Y] [CompleteSpace Y] [WSpace Y] [Space Y]
    {F : Flight X} (P : F.Port Y) (hw : ∀ j, WMap (P j)) :
    PoolLimits P

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
