module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.RadiusVariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryRates
public import Mathlib.Analysis.Convex.Function

/-!
# The flow

Collecting intrinsic estimates (§C.5–6) under the target structure.
For W maps see WeakMaps; for flats on disks and annuli see FilteredBounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

open Tangent

variable {ι : Type}

/-- Geometry of a port configuration and two ways to read solutions. -/
structure GeometricPeriods.{u} (P : ι → Port S) : Prop where
  frontier (i : ι) : frontier (P i).disk = range ((P i).read 0)
  laws :
    IsOpen (ocean P) ∧ interior (sea P) = ocean P ∧
    sea P = ocean P ∪ ⋃ i, range ((P i).read 0)
  solution {X : Type u} [MetricSpace X] [WSpace X] (a : ι → X) (f : S → X) :
    (∃ g, Filled P a g ∧ EqOn g f (sea P)) ↔
    ContinuousOn f (sea P) ∧ WeakHarmonic f (ocean P) ∧ ∀ i z, f ((P i).read 0 z) = a i
  collar {h : ℝ} (hh : 0 < h) (hp : Legal (puff P h)) :
    (∀ i, Width P i h ∧ ∀ s ∈ Ioo 0 h, ∀ z, (P i).read s z ∈ ocean P ∩ bay P)

def boundaryVariation {X : Type*} [MetricSpace X] [Space X] (P : ι → Port S)
    (a : ℝ → ι → X) (f : ℝ → S → X) (t : ℝ) : ℝ :=
  -(∑' i, ∫ θ in 0..2 * Real.pi,
    pair (normal (f t) (P i) (a t i) (Circle.exp θ)) (forward a t i))

/-- A few consequences including explicitly integrated first variation. -/
structure IntegratedVariation (P : ι → Port S)
    (X : Type*) [MetricSpace X] [Space X] [WSpace X] : Prop where
  radius_convex :
    ∃ s ∈ 𝓝 (0 : ι → ℝ),
      (∀ r ∈ s, Legal (widen P r)) ∧
      (∀ a : ι → X, ConvexOn ℝ s (fun r => fee (widen P r) a))
  integrated {l r : ℝ} (le : l ≤ r) {a : ℝ → ι → X} (ha : Tracks a l r)
    {f : ℝ → S → X} (hf : ∀ t ∈ Icc l r, Filled P (a t) (f t)) :
    IntervalIntegrable (boundaryVariation P a f) volume l r ∧
    fee P (a r) - fee P (a l) = ∫ t in l..r, boundaryVariation P a f t

/-- Estimates jointly, under the target hypotheses (some estimates don't
need them all). -/
structure FlowClaim.{u} : Prop where
  shore
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P) :
    GeometricPeriods.{u} P
  legal
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ι : Type} {P : ι → Port S} {h : ℝ} (hh : 0 ≤ h)
    (hp : Legal (puff P h)) :
    Legal P
  water : Water.{u}
  charge : Charge.{u}
  variation : Motion.{u}
  continuity : Whirl.{u}
  estuary
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P)
    (X : Type u) [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
    [DiskSpace X] [PureSpace X] [Nonempty X] :
    IntegratedVariation P X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
