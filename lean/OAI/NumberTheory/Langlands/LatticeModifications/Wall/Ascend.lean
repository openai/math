module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Upstream

/-! Closure: `ascendAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem ascendAPI {R : Roster} (S : Shape R) : AscendAPI S := by
  have := AG.chartedAPI R.k
  exact ascend (Concrete.watch S)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
