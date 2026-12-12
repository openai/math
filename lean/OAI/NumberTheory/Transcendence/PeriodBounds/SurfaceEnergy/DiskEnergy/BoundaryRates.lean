module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling

/-! # Continuity in level and data (*Arithmetic estimates* §C6) -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {ι : Type} {X : Type*} [MetricSpace X] [WSpace X] [Nonempty X]

def rpm (P : ι → Port S) (a : ι → X) (i : ι) : Circle → ℝ :=
  speed (SurfaceEnergy.fill P a) (P i) (a i)

def boundaryRate (P : ι → Port S) (a : ι → X) (i : ι) : ℝ :=
  Real.pi * ∫ z, rpm P a i z ^ 2 ∂OAI.Analysis.Harmonic.circleMeasure

structure ContinuousRates (P : ι → Port S) (a : ι → X) : Prop where
  solution (x : S) (hx : x ∈ bay P) :
    ContinuousAt (fun p => SurfaceEnergy.fill (widen P p.1) p.2.1 p.2.2) (0,a,x)
  speed (i : ι) (z : Circle) :
    ContinuousAt (fun p => rpm (widen P p.1) p.2.1 i p.2.2) (0,a,z)
  rate (i : ι) :
    ContinuousAt (fun p => boundaryRate (widen P p.1) p.2 i) (0,a)

class Whirl.{u} : Prop where
  motion
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P)
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [Nonempty X]
    [CompleteSpace X] [DiskSpace X] (a : ι → X) :
    ContinuousRates P a

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
