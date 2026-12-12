module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.StopParameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowHeat
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve

/-!
# §G5: The elliptic pair and slow nodes (*Arithmetic estimates*)

Statements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology
open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Vec
open scoped UpperHalfPlane MatrixGroups

section
variable [Digit]
variable {α : Type}

abbrev StickPair (B : Batch α) := Stick B × Stick B

namespace Oven

variable {B : Batch α} (o : Oven B)

abbrev tick (i : α) := CuspComparison.shallow (o.k i)

/-- Raw distance vanishes on the macroscopic scale (square convention). -/
def Together (x y : Stick B) : Prop :=
  Tendsto (fun i => dist (x i) (y i) ^ 2 / o.r i) B.U (𝓝 0)

def PairsTogether (x y : StickPair B) : Prop :=
  o.Together x.1 y.1 ∧ o.Together x.2 y.2

variable [B.VanishingBatch]

def seed (a : Activation B) : StickPair B :=
  (o.pinch (a.minus _), o.pinch (a.plus _))

def clippedMesh (x : StickPair B) : StickPair B :=
  ((fun i => (heated (o.k i) (x.1 i, x.2 i)).1),
   (fun i => (heated (o.k i) (x.1 i, x.2 i)).2))

/-- Operation ℛ of §§G5–6: heat then clamp (sequences). -/
def R (x : StickPair B) : StickPair B :=
  ((fun i => (step (o.k i) o.C (x.1 i, x.2 i)).1),
   (fun i => (step (o.k i) o.C (x.1 i, x.2 i)).2))

/-- Slow node. -/
structure Slow (x : Stick B) : Prop where
  clamped (i : α) : Clamped (o.k i) o.C (x i)
  little : Tendsto (fun i => dist (x i) (wick B i) / o.r i ^ (3 / 4 : ℝ)) B.U (𝓝 0)

/-! ## The disk fields -/

/-- Disk of the original activation pair. -/
def pristine (a : Activation B) (i : α) :=
  disk (a.minus Therm.unit i) (a.plus _ i)

/-- Disk of the seed (clamped activation pair). -/
def fieldDisk (a : Activation B) (i : α) :=
  disk ((o.seed a).1 i) ((o.seed a).2 i)

/-! ## Estimates -/

structure Begins (P : PairGauge) (a : Activation B) (R₀ : SurfaceMetric.LevelThreeModel) : Prop where
  square (i : α) :
    (pair (a.minus Therm.unit i) (a.plus _ i)).act toF =
      StateSpace.cfamily (fun _ => a.plus _ i)
  square_disk (i : α) (g : SL(2,ℝ)) :
    pristine a i (g • UpperHalfPlane.I) =
      StateSpace.cfamily (fun _ => (a.plus _ i).act (scene Unit g))
  lip (i : α) : ∃ C, LipschitzWith C (o.fieldDisk a i)
  near (z : α → ℍ) :
    Tendsto (fun i => dist (pristine a i (z i)) (o.fieldDisk a i (z i)) ^ 2 / o.r i) B.U (𝓝 0)
  gentle :
    CuspComparison.Gentle B.U R₀.p (o.fieldDisk a) o.k o.tick
  initial :
    o.PairsTogether (o.seed a) (a.minus _, a.plus _)
  slow₁ : o.Slow (o.seed a).1
  slow₂ : o.Slow (o.seed a).2
  stable :
    o.PairsTogether (o.R (o.seed a)) (o.seed a)
  realization :
    o.PairsTogether (o.R (o.seed a)) (a.minus _, a.plus _)
  stable_pre :
    o.PairsTogether (o.clippedMesh (o.seed a)) (o.seed a)
  cost_pre :
    let x := o.clippedMesh (o.seed a)
    Tendsto (fun i => o.tick i / o.r i * P.H (x.1 i) (x.2 i)) B.U (𝓝 0)
  maintains {x y : Stick B} (hx : o.Slow x) (hy : o.Slow y) :
    let u := o.R (x,y)
    o.Slow u.1 ∧ o.Slow u.2 ∧ P.LowCost o.K u.1 u.2

end Oven
end

/-- §G5: estimates for the elliptic pair and the class of slow inputs. -/
class EllipticClaim : Prop where
  [facts : Arena.Facts]
  meter [Digit] : Matches gauge
  begins [Digit] {P : PairGauge} (hP : Matches P)
      {d : Therm → Bond} {α : Type} (B : Batch α)
      [B.VanishingBatch] [∀ i, (B.arena i).Spry]
      (o : Oven B)
      (a : Activation B) (ha : a.TracedActivation o.K d)
      (r : SurfaceMetric.LevelThreeModel) (hc : a.Theta o.K r.p) (hb : o.Starts a) :
    o.Begins P a r

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
