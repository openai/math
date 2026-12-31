module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightAtlas
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.Gauge
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutters

/-!
# Closure: WeightAtlasAPI
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem weightAtlasAPI (R : Roster) : WeightAtlasAPI R := by
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  have := AG.chartedAPI R.k
  have := AG.Concrete.miniEtaleAPI R.k
  have := wetAPI R
  have := rainGuttersClosed R
  exact Reading.rainWeight R (fun S n => S.atlas_pqp n)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
