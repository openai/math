module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Show
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bathing
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureRainy
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Exhibit

/-! Closure: `screenAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem screenAPI (R : Roster) : ScreenAPI R := by
  have := AG.chartDim R.k
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  have := AG.Concrete.miniEtaleAPI R.k
  have := rainy R
  have := scanAPI R
  have := exhibitAPI R
  exact bathe R

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
