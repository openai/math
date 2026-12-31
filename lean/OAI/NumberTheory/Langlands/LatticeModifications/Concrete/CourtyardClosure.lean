module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.AG.BuildModel

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Courtyard
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-!
Closure for CourtyardAPI.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall

open scoped AG.Concrete

theorem courtyard (k : Type) [Field k] [ChowField k] : CourtyardAPI k := by
  exact courtyardAPI k

attribute [scoped instance] courtyard

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
