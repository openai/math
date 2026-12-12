module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy

/-!
# Product formula

Statement for *Arithmetic estimates* §C6: the fee adds for products with Euclidean product
metric when disk interpolation is intertwined. We require intertwining only
at centers and use arbitrary finite products and a map into another space
(rather than e.g. just the literal Cartesian product target). We even allow
coordinate weights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

class Mosaic.{u,v,w} : Prop where
  add_finite
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {J : Type u} [Fintype J] {X : J → Type v}
    [∀ j, MetricSpace (X j)] [∀ j, WSpace (X j)] [∀ j, Space (X j)]
    [∀ j, CompleteSpace (X j)] [∀ j, DiskSpace (X j)]
    [∀ j, PureSpace (X j)] [∀ j, Nonempty (X j)]
    {Y : Type w} [MetricSpace Y] [WSpace Y] [Space Y]
    [CompleteSpace Y] [DiskSpace Y] [PureSpace Y]
    {g : (∀ j, X j) → Y}
    (hw : ∀ (u : ∀ j, C(Circle, X j)) (v : C(Circle, Y)),
      (∀ z, g (fun j => u j z) = v z) → g (fun j => wCenter (u j)) = wCenter v)
    {r : J → ℝ}
    (hd : ∀ x y, dist (g x) (g y) ^ 2 = ∑ j, r j * dist (x j) (y j) ^ 2)
    (a : ι → ∀ j, X j) :
    fee P (g ∘ a) = ∑ j, r j * fee P (fun i => a i j)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
