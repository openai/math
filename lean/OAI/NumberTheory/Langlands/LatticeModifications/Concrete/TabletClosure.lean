module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tablet
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LusterClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-!
Calibration marker closure.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem tabletLaw [Good (pt R.k)] : S.TabletLaw := by
  have := J.haveValid
  exact Shape.tabletLaw

attribute [scoped instance] tabletLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
