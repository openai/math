module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Totem
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureRainy
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Color

/-!
# Closure: ExhibitAPI
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem exhibitAPI (R : Roster) : ExhibitAPI R := by
  have := rainy R
  have := colorAPI R
  have := J.haveValid
  open scoped Concrete in
    exact exhibit_of_beacon R (fun _ => rainBeacon)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
