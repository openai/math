module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau

/-! Height glossary checkpoint. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem sightline {R : Roster} {S : Shape R} {A : Ordnance S}
    {F : FieldOver R.toGround} {C : Scene S F}
    {t : unitBall F.K} (h : A.Active C t) (X : A.Rig) :
    X.M.Calibrated X.r t C := by
  have := plateauAPI R
  exact h.calibrated X

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
