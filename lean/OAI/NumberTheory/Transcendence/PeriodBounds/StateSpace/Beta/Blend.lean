module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CostCertificate
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter

/-!
# Cost certificates via averaging

For the intermediate permutational averaging operations in *Arithmetic estimates* §D.5.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Stamp

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Set
open scoped OAI.NumberTheory.Transcendence.Schanuel Topology

structure Gentle {X : Type 1} [MetricSpace X] [WSpace X] [Space X]
    (F : X → X) : Prop where
  lip : LipschitzWith 1 F
  le {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
     [IsSurface S] [CompactSpace S]
     {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P) (x : ι → X) :
    fee P (F ∘ x) ≤ fee P x

structure AverageCosts (X : Type 1) [MetricSpace X] [CompleteSpace X] [WSpace X] [Space X] :
    Prop where
  isometry {F : X → X} (hw : WMap F) (hi : Isometry F) :
    Gentle F
  average {J : Type} [Finite J] [Nonempty J]
      {F : J → X → X} (h : ∀ j, Gentle (F j)) :
    Gentle (fun x => av (fun j => F j x))
  lim {F : ℕ → X → X} (h : ∀ n, Gentle (F n))
      {T : X → X} (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (T x))) :
    Gentle T
  certify {F : X → X} (h : Gentle F) :
    Drop F
  restrict {F : X → X} (h : Gentle F)
      {Y : Type 1} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      {i : Y → X} (hw : WMap i) (hi : Isometry i)
      (hr : MapsTo F (range i) (range i)) :
    ∃ G, Gentle G ∧ ∀ y, i (G y) = F (i y)

class CostAveraging : Prop where
  averageCosts
      {X : Type 1} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X] :
    AverageCosts X

end OAI.NumberTheory.Transcendence.PeriodBounds.Stamp
