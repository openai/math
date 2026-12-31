module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.AuxSweepProof
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision

/-!
# Auxiliary sweeping closure
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall Lightbox
open scoped AG.Concrete

theorem lightbox_sweep (R : Roster) : BroadSweep R := by
  have := chowField R.k R.p
  intro A u v B a t l r r' c P pow x
  exact broadSweep R r r' c pow x

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
