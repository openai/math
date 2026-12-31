module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Recoil

/-!
# Concrete readings on a peak

Select a realization by a frame with satellite cable (`Cradle`).
Use a point of the peak over the activated layer point,
with direction given generically by homogeneous coordinates:
`(t^step, cable's zeroth digits)`.
Use its vertical evaluations. Defined by choice if possible,
junk value otherwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Ordnance Shape

variable {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S}
variable {F : FieldOver R.toGround} {e : Season f F}

namespace CC

abbrev env (F : FieldOver R.toGround) := F.valEnv zero_lt_one

def windVec (e : Season f F) (v : S.Rung → unitBall F.K) : S.LandVec F.ring :=
  landVec (A:=F.ring) (f.sprout e.t) (row v)

/-- Peak point over a central pilot with vector. -/
structure Flew (X : A.PeakBody f) (e : Season f F) (d : A.D.Stone)
    (p : Pilot S F) (v : S.Rung → unitBall F.K) (x : X.P.space F.ring) : Prop where
  layer : X.r.Arrived e.t p d (X.port.app x)
  dir : f.Represents ((windVec e v).map (env F).ι rfl)
    (f.land.map (env F).ι (X.P.dir.app x))

def Fare (X : A.PeakBody f) (d : A.D.Stone) (b : e.Pair)
    (m : VDivR X.farm.param →ₗ[ℝ] ℝ) : Prop :=
  ∃ a : Cradle e, a.site = b ∧ ∃ x, Flew X e d a.x.pilot a.vec x ∧
    ∃ h, m = VDivR.eval (env F) x h

end CC

namespace OnPeak
open CC

scoped instance vent : Vent where
  read X _ e d x y := Classical.epsilon (Fare X d (e:=e) (Scene.twice x y))

lemma realizes {X : A.PeakBody f} {d} {x y : e.C.Strings}
    (h : ∃ m, Fare X d (e:=e) (Scene.twice x y) m) :
    Fare X d (e:=e) (Scene.twice x y) (X.dome.read e d x y) :=
  Classical.epsilon_spec h

inductive Roof (f : Fan S) :
    {D : Setting R} → Trait S → Precision S → Dome D f → Prop
| ofPeak {A : Ordnance S} (X : A.PeakBody f) : Roof f A.T A.N X.dome

scoped instance roofs : Roofs where
  excellent := Roof _

end OnPeak
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
