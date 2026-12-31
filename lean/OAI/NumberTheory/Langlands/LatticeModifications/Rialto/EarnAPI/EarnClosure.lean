module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.EarnAPI
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.AcceptClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.FloorClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.MassAPI.MassClosure
import OAI.NumberTheory.Langlands.AG.BevAPI.BevClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Earn.Claim

/-! # Earned relations
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto

open AG
open scoped Concrete

attribute [local instance] CourtAPI.proved MassAPI.proved BevAPI.proved

theorem EarnAPI.proved (R : Wall.Roster) : EarnAPI R := by
  have := chowField R.k R.p
  exact Earn.claim R

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
