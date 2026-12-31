module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LusterClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Plumb
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.PlumbChart
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleBasis
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.AffPosClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle

/-!
Positive wing and projective line.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem satin [Good (pt R.k)] : S.Satin := by
  have := R.basisTheorem
  have := roomLawTheorem R
  have := R.meadowQPTheorem
  have := wingIsolationTheorem R
  constructor
  intro l _ X f hx x z hz
  have u := (Shape.thin_pqp hx).chart
  have := u.good
  have i := Shape.glint hx x
  rw [Shape.wingMoment,R.degree_flat _ i]
  refine (Fid.positive_test hx.charted hx.dim u ?_ (i.comp (Ground.isolated_flat ..)) hz).1
  rw [S.overhead_eq,Nat.card_eq_fintype_card]

attribute [scoped instance] satin

theorem projLineOK (G : Ground) : ProjMap (ProjLine.π (pt G.k)) := by
  exact Grass.projMap (by intro A x; rw [QC.free_obj]; infer_instance) 1

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
