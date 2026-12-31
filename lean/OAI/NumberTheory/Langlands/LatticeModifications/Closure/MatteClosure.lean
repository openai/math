module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Matte
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.RakeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LiftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.AG.Concrete.FloorClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Matte.Finish

/-! # Matte closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Wall
variable {R : Roster}

public theorem rigMatteAPI (S : Shape R) : RigMatteAPI S := by
  open scoped AG.Concrete Concrete in
  exact Matte.rigFinish S

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
