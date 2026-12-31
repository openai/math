module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelBake
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Hearth
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure

/-!
# Hearth closure
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall AG
open scoped AG.Concrete

attribute [local instance] chartedAPI

theorem rehearth {R : Roster} (S : Shape R) : S.Hearth := by
  have := chowField R.k R.p
  exact S.hearth

attribute [scoped instance] rehearth

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
