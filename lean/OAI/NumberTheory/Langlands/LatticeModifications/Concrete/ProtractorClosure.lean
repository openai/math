module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Protractor
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ProtractorProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TabletClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.DuneClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PorticoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.StreamClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LusterClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleBasis
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure

/-!
Marker verification closure.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

theorem protractor {R : Roster} (S : Shape R) : ∃ _ : Good (pt R.k), S.Protractor := by
  have := J.haveValid
  have := angleLawTheorem R
  have := R.meadowQPTheorem
  have := R.basisTheorem
  have := roomLawTheorem R
  have := wingIsolationTheorem R
  have := openSurjAPI R.k
  have g : Good (pt R.k) := inferInstance
  exact ⟨g, S.protractor⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
