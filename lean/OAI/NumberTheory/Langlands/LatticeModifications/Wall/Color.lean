module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chip
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Skylight
import OAI.NumberTheory.Langlands.AG.ClosureRange
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure

/-!
# Closure: ColorAPI
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem colorAPI (R : Roster) : ColorAPI R := by
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  have := AG.rangeAPI R.k
  exact rainGlass R (fun S n => S.atlas_pqp n)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
