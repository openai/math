module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LugInk
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LugInkProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-!
# LugInk concrete closure

Depends on `AG.Concrete.Closure`.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall
open scoped AG.Concrete

scoped instance (R : Roster) [ReelBase R] : LugInk R := by
  have := chowField R.k R.p
  exact lugInk R

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
