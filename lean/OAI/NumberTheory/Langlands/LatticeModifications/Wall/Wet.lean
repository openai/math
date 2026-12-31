module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.AG.EtaleSource
import OAI.NumberTheory.Langlands.AG.MiniEtaleDiagonal
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiningMake
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bathing

/-! Closure: `wetAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem wetAPI (R : Roster) : WetAPI R := by
  have := AG.chartDim R.k
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  have := AG.Concrete.miniEtaleAPI R.k
  have := AG.chartedExtra R.k
  have := AG.etaleSourceAPI (k := R.k)
  have := lining R
  exact wet R (fun _ _ _ => AG.MiniEtale.diagonal)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
