module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.ScalarCosts

/-!
# Product and collar statements

Additional API. Binary product additivity (`Shell.fee_map₂`).
`CollarFlux`: flux estimate with just an average discrepancy at the rim.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

class Shell.{u,v,w} : Prop where
  fee_map₂
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [DiskSpace X] [PureSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y]
    [DiskSpace Y] [PureSpace Y] [Nonempty Y]
    {Z : Type w} [MetricSpace Z] [WSpace Z] [Space Z] [CompleteSpace Z]
    [DiskSpace Z] [PureSpace Z] [Nonempty Z]
    {g : X → Y → Z} (hw : WMap₂ g)
    (hd : ∀ x x' y y', dist (g x y) (g x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2)
    (a : ι → X) (b : ι → Y) :
    fee P (fun i => g (a i) (b i)) = fee P a + fee P b

class CollarFlux.{u} : Prop where
  rim_influx
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {a : ι → ℝ} {f : S → ℝ} (hf : Filled P a f)
    {i : ι} {w : ℝ} (hw : Width P i w) :
    influx P a i = 2 * Real.pi / w * ∫ z, (f ((P i).read w z) - a i) ∂OAI.Analysis.Harmonic.circleMeasure
  rim_flux
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {κ : Type} [Finite κ] {Q : κ → Port T} (hQ : Legal Q)
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [DiskSpace X]
    {a : ι → X} {b : κ → X} {f : S → X} {g : T → X} (hf : Filled P a f) (hg : Filled Q b g)
    {i : ι} {j : κ} {w : ℝ} (hw : Width P i w) (hw' : Width Q j w)
    (he : a i = b j) (y : X) :
    |flux f (P i) (a i) y - flux g (Q j) (b j) y| ≤
      dist (a i) y * (2 * Real.pi / w) *
        ∫ z, dist (f ((P i).read w z)) (g ((Q j).read w z)) ∂OAI.Analysis.Harmonic.circleMeasure

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
