module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.HayLaw.Hay
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Alfalfa
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle

import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure

/-!
Hay law activation.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem hayLaw (G : Ground) : G.HayLaw := by
  have := G.basisTheorem
  exact G.alfalfa

attribute [scoped instance] hayLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
