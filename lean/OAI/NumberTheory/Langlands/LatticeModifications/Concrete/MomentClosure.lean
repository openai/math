module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.API
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Craft
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.DzeroClosure
import OAI.NumberTheory.Langlands.AG.Cup.Closure

/-!
# Marker reel activation
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG Wall Rialto.Moment
open scoped AG.Concrete

theorem reelAPI {R : Roster} [Good (Space.pt R.k)] (S : Shape R) : ReelAPI S := by
  have _h : ChowField R.k := chowField R.k R.p
  exact reel soundDzeroAPI

attribute [scoped instance] reelAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
