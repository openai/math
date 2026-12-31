module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.WallTune
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc.Pool

/-!
# Lifting a tune to a layer
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory

class AuditoriumAPI (R : Roster) : Prop where
  seated {S : Shape R} {O : Layer S} {D : Setting R} {F : FieldOver R.toGround}
    {C : Scene S F} {Q : Osc F} (v : O.Valid) (r : Reading D O)
    {t : unitBall F.K} (ht : 0 < -Real.log ‖t‖)
    (x : C.Tune Q) :
    ∃ y : LocallyConstant D.Stone (O.space Q.poolBall),
      (∀ d, core.proj R.p _ (O.t.app (y d)) = Q.incl.ball t) ∧
      ∀ d (f : Q.Hom F.osc), r.Arrived t (x.map f).toFramed.pilot d
        (O.space.map f.poolBallMap (y d))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
