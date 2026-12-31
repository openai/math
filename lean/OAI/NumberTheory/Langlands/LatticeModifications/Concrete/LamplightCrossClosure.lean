module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.CrossTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.CrossWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.SleeveClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.CrossTurnProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.CrossWallProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HomeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PlainClosure

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EaselProof

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG Wall Lamp
open scoped AG.Concrete

variable (R : Roster) [ReelBase R] [Subsingleton R.I]

@[scoped instance 100]
theorem lampCrossTurn : CrossTurn R := by
  have := lampHomeAPI R
  have := HomeAPI.plateau (R := R)
  exact crossTurn R plainValid

@[scoped instance 100]
theorem lampCrossWall : CrossWall R := by
  have := lampHomeAPI R
  have := HomeAPI.plateau (R := R)
  have := sageExchange R
  exact crossWall R

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
