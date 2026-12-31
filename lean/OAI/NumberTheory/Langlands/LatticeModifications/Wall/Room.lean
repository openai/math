module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TransverseAPI
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RoomProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePruning

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem roomLawTheorem (R : Roster) : RoomLaw R := by
  have := AG.chartedAPI R.k
  have := R.meadowQPTheorem
  have := pruning R.toGround
  exact roomLaw R

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
