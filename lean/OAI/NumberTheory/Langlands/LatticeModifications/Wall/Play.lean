module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Play
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Meadow
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Awning
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! Closure: `playAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem playAPI (R : Roster) : Deck.PlayAPI R := by
  have := AG.chartedAPI R.k
  exact Deck.play R (Ground.meadow_perfectQP R.toGround)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
