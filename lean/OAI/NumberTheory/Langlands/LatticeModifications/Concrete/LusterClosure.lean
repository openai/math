module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Luster
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ArenaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VFlare
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Faience
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.StreamClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PorticoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleBasis
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure

/-!
Singleton calibration input activated.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem luster [Good (pt R.k)] : S.Luster := by
  have := angleLawTheorem R
  have := R.basisTheorem
  have := roomLawTheorem R
  have := R.meadowQPTheorem
  have := wingIsolationTheorem R
  have := openSurjAPI R.k
  constructor
  · intros; apply Shape.flare <;> assumption
  · intros; apply Shape.exists_tabletAt <;> assumption

attribute [scoped instance] luster

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
