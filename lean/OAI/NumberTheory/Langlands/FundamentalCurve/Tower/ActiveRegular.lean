module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Venue.Medium.PacketOptimizer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension.ActiveTest
public import OAI.NumberTheory.Langlands.ResolutionRegular
import OAI.NumberTheory.Langlands.KeepsOpt
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Regularity by packet recovery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

variable {S : WireSys B.R.N}

namespace Venue

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {r : ℝ} {t : Tape B.P r} {v : t.Valid} {w : ℝ}
  {e : Venue S} {s : Sample e.base.P G} {l : t.Label G}

namespace Medium

open scoped NNReal

variable [KernelAPI] [e.R.Ambient] [OptimizationAPI] [FiniteTestAPI] [S.Attained]

variable (H : e.Medium v s l)

include H

private theorem wins (L : CutTilt (e.model.bundle X).Cut)
    (hL : L.Uses (Set.range (e.model.cut (X := X)))) (z : ℝ) (p : (e.model.bundle X).Cut) :
    ∃ q, (e.model.bundle X).payoff L z p ≤
      (e.model.bundle X).payoff L z (e.model.cut q) := by
  let t : ℝ≥0 := ⟨|z|+1, by positivity⟩
  let M : CutTilt _ := (t,⊥) :: L
  have hM : M.Uses (Set.range (e.model.cut (X := X))) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨⊥,e.emb.app_bot⟩
    exact hL i hi
  let w := M.weightSum - z
  have hw : 0 < w := by
    have : M.weightSum = |z|+1 + L.weightSum := CutTilt.weightSum_cons ..
    unfold w
    rw [this]
    linarith [le_abs_self z,L.weightSum_nonneg]
  have payoff : (e.model.bundle X).payoff L z = (e.model.bundle X).payoff M (M.weightSum - w) := by
    rw [show M.weightSum - w = z from sub_sub_cancel _ _]
    funext
    simp [Bundle.payoff,M]
  obtain ⟨q,hq⟩ := H.exists_cut_hn_gt hM hw
  refine ⟨q, ?_⟩
  rw [payoff, Bundle.payoff_charges, Degree.reward_eq_net, hq, Degree.net_hn_gt]
  exact Degree.net_le_profit ..

theorem regular : e.model.Regular := by
  have h : e.model.Optimized := by
    refine e.model.optimized_of_dominates ?_
    intro X L z p
    refine H.wins _ ?_ z p
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact ⟨_,rfl⟩
  exact ⟨inferInstanceAs e.R.Coherent,inferInstance,fun _ => h.dense (fun p => (H.core p).visible),h⟩

end Medium
end Venue

namespace Active

variable (A : T.Atlas) [A.Valid] {e : T.Active y}

namespace Extension

variable (E : e.Extension S) [E.Invariant] [e.Front A] [SecondCountableTopology T.K]
  [KernelAPI] [e.R.Ambient] [OptimizationAPI] [FiniteTestAPI] [e.Valid] [S.Attained]

include A

theorem regular : E.model.Regular := by
  let v : Venue S := { base := e.base, m := e.m, emb := E.emb }
  have := e.front_valid A
  have H : v.Medium A.tapeValid e.tower.sample A.label := {
    neutral := e.neutral_bundle
    core := E.core
    stable := fun p z => Invariant.act (E := E) p z
    tape_valid := (e.atlas A).tapeValid
    label_valid := (e.atlas A).labelValid
    good := e.front_good A
    kernel := fun hw f => ⟨_,E.kernel_cut A hw f⟩ }
  have : v.R.Ambient := inferInstanceAs e.R.Ambient
  exact H.regular

end Extension
end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
