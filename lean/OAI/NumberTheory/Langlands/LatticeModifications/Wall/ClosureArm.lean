module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallArm
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recruit
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BodyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen

/-! Closure: `armAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem armAPI (R : Roster) : ArmAPI R := by
  have := bodyAPI R
  have := scanAPI R
  have := screenAPI R
  exact BodyAPI.arm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
