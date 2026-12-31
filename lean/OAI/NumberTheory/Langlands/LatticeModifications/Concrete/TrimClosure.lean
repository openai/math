module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimOrient
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimStrong
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure

/-!
Raw trim orientation closures.
Kept separate to avoid potential cycle with Warm (marker).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall
open scoped AG.Concrete

private theorem fieldG (G : Ground) : AG.ChowField G.k := AG.chowField G.k G.p
attribute [local instance] fieldG

theorem trimOrientLaws (R : Roster) : TrimOrientLaws R := by
  exact prove_trimOrientLaws R

attribute [scoped instance] trimOrientLaws

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
