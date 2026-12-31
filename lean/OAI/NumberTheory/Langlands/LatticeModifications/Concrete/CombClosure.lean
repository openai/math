module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Comb
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.CutChargeClosure
import OAI.NumberTheory.Langlands.AG.EO.Scale
import OAI.NumberTheory.Langlands.AG.Net.StackClosure

/-! # Sifting and actual projection -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open Wall Mint
open scoped AG.Concrete

local instance (G : Ground) : AG.ChowField G.k :=
  AG.chowField G.k G.p

theorem sifting (G : Ground) : Node.Sifting G.k G.p := by
  exact fun X => AG.EO.part_charge_frobG G.p X.closed

theorem neatLaw (G : Ground) : Node.NeatLaw G.k G.p := by
  have := eAPI G.k
  intro _ _ _ _ _ _ _ _ _ _ a b e
  exact (sifting G).neatLaw a b e

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
