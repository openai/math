module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PlazaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PorticoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.StreamClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Revolve
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rally
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CrystallineClosure
import OAI.NumberTheory.Langlands.AG.SceneClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure

/-!
Orbit closure.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem orbitLaw : S.OrbitLaw := by
  have := J.haveValid
  have := sceneAPI R.k
  exact S.revolve

attribute [scoped instance] orbitLaw

theorem crossingLaw : S.CrossingLaw := by
  have := sceneAPI R.k
  exact S.crossingLaw

attribute [scoped instance] crossingLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
