module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cashmere
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.SatinClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weave
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.StreamClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PorticoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.CrystallineClosure

/-!
Weaving closure.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem cashTheorem [Good (pt R.k)] : S.Cashmere := by
  have := J.haveValid
  have := R.meadowQPTheorem
  exact Shape.cashmere (projLineOK _)

attribute [scoped instance] cashTheorem

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
