module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.SoundDzero
import OAI.NumberTheory.Langlands.AG.Concrete.FloorClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.RoseProjective
import OAI.NumberTheory.Langlands.AG.CartierProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.DzeroProof

/-! # Dzero derivations closure -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall.Counter.Battalion

attribute [local instance] AG.chartedAPI AG.cartierAPI
open scoped AG.Concrete

theorem soundDzeroAPI : SoundDzeroAPI := by
  intro R _ _ _ B _
  have := AG.stampAPI
  have := AG.chowField R.k R.p
  exact soundDzero B

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
