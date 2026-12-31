module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Color

/-!
# Concrete reel closure: reel base law
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall

scoped instance (R : Roster) : ReelBase R := by
  have := wrapAPI R.k
  have := colorAPI R
  exact reelBase R

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
