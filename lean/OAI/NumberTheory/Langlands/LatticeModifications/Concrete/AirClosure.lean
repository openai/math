module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.OnAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.CarryAPI
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Broadcast.OnAirProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ScepterClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure

/-! # Activation supplement for Air -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG Wall Mint Aster
open scoped AG.Concrete

theorem airKit (R : Roster) :
    ChargeAPI R.k ∧ WK.StackAPI R.k ∧ CarryAPI R.toGround ∧ MarkerAPI R.p R.k R.n R.E := by
  have := chowField R.k R.p
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

theorem onAir {R : Roster} [ReelBase R] [R.Valid] [Subsingleton R.I]
    {S : Shape R} {A : Ordnance S} (a : A.Armed) (b : A.Body) (p : A.D.Portrait) :
    OnAir A b := by
  have := scanAPI R
  exact @Broadcast.onAir _ _ _ _ _ _ a b (@scepter _ _ _ _ _ a b p)

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
