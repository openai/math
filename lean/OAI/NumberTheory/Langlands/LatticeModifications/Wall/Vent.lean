module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.EigerBody
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.View
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving

/-!
# Readings on peak stages

Interface for classical evaluations on a fixed season. Assumes a choice of evaluation
and laws: compatibility with central unary maps (dock), transition maps between peaks,
row interpretation. Excellence implies collar constancy, radial wall comparison
and browsing (view). The cost/sampler laws are provided separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Ordnance

variable {R : Roster} {S : Shape R}
variable {A : Ordnance S} {f : Fan S}
variable {F : FieldOver R.toGround}

/-- Choice of measured readings on peak models. -/
class Vent where
  read {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S}
    (X : A.PeakBody f) {F : FieldOver R.toGround}
    (e : Season f F) (d : A.D.Stone) (x y : e.C.Strings) :
    VDivR X.farm.param →ₗ[ℝ] ℝ

variable [Vent]

@[instance_reducible]
def Ordnance.PeakBody.dome (X : A.PeakBody f) : Dome A.D f where
  O := X.screen
  M := X.farm
  xi := X.P.xi
  read := Vent.read X


/-- Properties of peak evaluation. All uses are on pairs that fit at the entrance. -/
class VentLaw [Vent] [Roofs] : Prop extends SteadyRoofs, RadialRoofs, BrowseRoofs where
  excellent {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S}
    (X : A.PeakBody f) : X.dome.Excellent A.T A.N
  touch {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S}
    (X : A.PeakBody f) {F : FieldOver R.toGround} {e : Season f F}
    (h : e.Active A.T A.N) (d) {x y} (p : e.Fits x y) :
    ∃ t : X.farm.param.Touch, X.dome.read e d x y = e.L • t.eval
  read_arrow {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S}
    {X Y : A.PeakBody f} (i : X.Arrow Y) {F : FieldOver R.toGround} {e : Season f F}
    (h : e.Active A.T A.N) (d) {x y} (p : e.Fits x y) (α) :
    Y.dome.read e d x y (i.phi.transplant.fee α) = X.dome.read e d x y α
  read_dock {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S}
    {X : A.Rig} {Y : A.PeakBody f} (i : X.Dock Y)
    {F : FieldOver R.toGround} {e : Season f F}
    (h : e.Active A.T A.N) (d) {x y} (p : e.Fits x y) (α) :
    Y.dome.read e d x y (i.phi.transplant.fee α) = X.M.read X.r e.t x d α

variable [r : Roofs] [vl : VentLaw]
include r vl

namespace Ordnance

lemma PeakBody.excellent (X : A.PeakBody f) : X.dome.Excellent A.T A.N :=
  VentLaw.excellent X

variable {e : Season f F}

lemma PeakBody.touch (X : A.PeakBody f) (h : e.Active A.T A.N) (d) {x y} (p : e.Fits x y) :
    ∃ t : X.farm.param.Touch, X.dome.read e d x y = e.L • t.eval :=
  VentLaw.touch X h d p

lemma PeakBody.Arrow.read {X Y : A.PeakBody f} (i : X.Arrow Y)
    (h : e.Active A.T A.N) (d) {x y} (p : e.Fits x y) (α) :
    Y.dome.read e d x y (i.phi.transplant.fee α) = X.dome.read e d x y α :=
  VentLaw.read_arrow i h d p α

lemma Rig.Dock.read {X : A.Rig} {Y : A.PeakBody f} (i : X.Dock Y)
    (h : e.Active A.T A.N) (d) {x y} (p : e.Fits x y) (α) :
    Y.dome.read e d x y (i.phi.transplant.fee α) = X.M.read X.r e.t x d α :=
  VentLaw.read_dock i h d p α

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
