module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rainfall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CoreCase
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DockLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Piazza
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CruiseProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure

/-!
Trim and cruise dimensions.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

variable {R : Roster} (S : Shape R)

theorem trimHall : S.Hall := by
  exact ⟨S.perfectQP_trim⟩

attribute [scoped instance] trimHall

theorem coreStore : S.Store := by
  exact S.store

attribute [scoped instance] coreStore

theorem cruiseLaw : S.CruiseLaw := by
  have := prove_dockOrientLaws R
  exact S.cruiseLaw

attribute [scoped instance] cruiseLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
