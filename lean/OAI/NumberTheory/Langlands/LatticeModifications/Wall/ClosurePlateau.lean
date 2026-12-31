module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shale
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Nice.Pennon
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Play
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Meadow
import OAI.NumberTheory.Langlands.AG.UltraClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! Closure: `plateauAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem plateauAPI (R : Roster) : PlateauAPI R := by
  have := AG.chartedAPI R.k
  have := playAPI R
  have := AG.ultraChartedTheorem R.k
  exact shale R AG.UltraCharted.repExact (Ground.meadow_perfectQP R.toGround) Model.Nice.pennon

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
