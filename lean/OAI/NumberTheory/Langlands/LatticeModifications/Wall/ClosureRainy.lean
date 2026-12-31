module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shower
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutters

/-!
# Closure: Rainy
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem rainy (R : Roster) : Rainy R := by
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  have := AG.chartedAPI R.k
  have := AG.Concrete.miniEtaleAPI R.k
  have := wetAPI R
  have := rainGuttersClosed R
  exact rainy_of_gutters R (fun S n => S.atlas_pqp n) (fun S _ _ _ h => S.climbActor le_top h)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
