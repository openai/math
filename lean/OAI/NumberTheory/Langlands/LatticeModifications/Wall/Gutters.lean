module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Gutter
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem rainGuttersClosed (R : Roster) : Gutters R := by
  open scoped Concrete in
    exact rainGutters R Concrete.watch

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
