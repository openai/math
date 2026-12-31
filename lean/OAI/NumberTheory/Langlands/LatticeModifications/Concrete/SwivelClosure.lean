module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Finery
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Swivel
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesClosure

/-! Expose also the intermediate rotation identity at fixed marker precision,
as invoked in `General.GeneralClosure` for the transfer law. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG _root_.CategoryTheory
open scoped AG.Concrete

theorem activateSwivel (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E] : uBranch.Swivel p k n E := by
  have := chowField k p
  apply Rotary.swivel
  intro σ v
  have s : IsPullback (chain.F p k 1 σ v) (chain.src ..) (chain.src ..)
      (latSpace.F p k n 1 σ) := .of_horiz_isIso ⟨rfl⟩
  refine ⟨s, ?_⟩
  change ((_ : ℚ) • chain.orient ..).base s = chain.orient ..
  have pp : (p : ℚ) ^ wordDim v ≠ 0 := by
    have := (Fact.out : p.Prime).pos; positivity
  rw [← Op.baseₗ_apply, map_smul, Op.baseₗ_apply, ChainTempo.orient_F, neg_mul, one_mul,
    zpow_neg, zpow_natCast, smul_smul, mul_inv_cancel₀ pp, one_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
