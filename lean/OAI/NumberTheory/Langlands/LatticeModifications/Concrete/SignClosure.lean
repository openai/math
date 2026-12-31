module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.SignLaw

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Neon
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure

/-!
Closure for sign geometry.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

theorem signLaw {R : Roster} (S : Shape R) : S.SignLaw := by
  exact S.signLaw

attribute [scoped instance] signLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
