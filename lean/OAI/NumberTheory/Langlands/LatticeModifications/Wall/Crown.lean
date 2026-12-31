module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Barley
import OAI.NumberTheory.Langlands.AG.BalconyClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand

/-! Closure: `crownAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem crownAPI {R : Roster} (S : Shape R) : CrownAPI S := by
  have := AG.chartDim R.k
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  have := AG.Concrete.miniEtaleAPI R.k
  have := AG.balconyAPI R.k
  have := landAPI S
  have := Shape.bedAPI_closed S
  open scoped AG.Concrete in
    exact barley S Shape.arborLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
