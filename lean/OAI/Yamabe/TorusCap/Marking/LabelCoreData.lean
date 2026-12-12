module

public import OAI.Yamabe.Monopole.GaugeWinding
public import OAI.Yamabe.Monopole.TorusWeights
public import OAI.Yamabe.TorusCap.DiskBundle.Basic

/-!
Lifted holonomy labels and permitted winding shifts.
-/

namespace OAI

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.Marking.Label

open Yamabe.Monopole

/-- Lifted pair. -/
abbrev LiftedPair := UniversalGaugeCover × UniversalGaugeCover

/-- The B,C central sign: generator of torsion in deck group. -/
def centralInvolution : UniversalGaugeCover :=
    UniversalGaugeCover.mk (fun i => if i = 0 then 1 else -1) 0

/-- Exponential in turns. -/
def liftedExponential (t : TorusAngles) : UniversalGaugeCover :=
  UniversalGaugeCover.mk (fun i => Sp1.diag (t.diag i.castSucc)) (t 3)

/-- Reference pair. -/
def base (t : TorusAngles) : LiftedPair := (liftedExponential t, 1)

/-- Projection to gauge group. -/
abbrev coverProjection : UniversalGaugeCover →* GaugeGroup := UniversalGaugeCover.toGau0

/-- Projection on pairs. -/
def pairProjection : LiftedPair →* GaugeGroup × GaugeGroup := coverProjection.prodMap coverProjection

/-- CoreHolonomy condition on ordinary pairs. -/
def CoreHolonomy (p : Slope) (x : GaugeGroup × GaugeGroup) : Prop :=
  x.1 ^ p.multiplicity = GaugeGroup.z ∧ x.2 = 1

/-- Separation radius for conjugacy classes above core. -/
def separationRadius (p : Slope) : ℝ :=
  Classical.epsilon fun r =>
    0 < r ∧ ∀ x y : LiftedPair, CoreHolonomy p (pairProjection x) → CoreHolonomy p (pairProjection y) →
      dist x y < 4 * r → IsConj x y

/-- Open neighborhood of core locus. -/
def window (p : Slope) : Set (GaugeGroup × GaugeGroup) :=
  pairProjection '' {x | ∃ y, CoreHolonomy p (pairProjection y) ∧ dist x y < separationRadius p}

/-- Matching a reference lifted conjugacy class. -/
def Match (p : Slope) (t : TorusAngles) (x : LiftedPair) : Prop :=
  ∃ y, IsConj y (base t) ∧ dist x y < separationRadius p

/-- Stabilizer among deck shifts. -/
def Permits (t : TorusAngles) (w : LiftedPair) : Prop :=
  pairProjection w = 1 ∧ IsConj (w * base t) (base t)

end Yamabe.TorusCap.Marking.Label

end

end

end OAI
