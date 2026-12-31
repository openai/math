module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Delivery
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Boulevard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shrine

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Mall
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AuxProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CairnProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle

/-!
Boulevard closure.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem boulevard : S.Boulevard := by
  have := R.basisTheorem
  have := prove_auxSliceLaw R
  exact S.boulevard

attribute [scoped instance] boulevard

theorem cairnLaw : S.CairnLaw := by
  exact S.cairnLaw

attribute [scoped instance] cairnLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
