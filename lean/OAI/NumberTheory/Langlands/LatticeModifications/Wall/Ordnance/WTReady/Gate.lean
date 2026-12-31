module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait

/-!
# Readiness for unary weight theory
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

structure Ordnance.WTReady {R : Roster} {S : Shape R} (A : Ordnance S) : Prop where
  unary : Subsingleton R.I
  body : A.Body
  portrait : A.D.Portrait

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
