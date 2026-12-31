module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Soundings
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure

/-! Closure: `landAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem landAPI {R : Roster} (S : Shape R) : LandAPI S := by
  have := AG.chartDim R.k
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  open scoped AG.Concrete in
    exact soundings S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
