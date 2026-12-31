module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Motion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws

/-!
# Sample clock laws
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open scoped Ac
open ArithmeticIntersections Arith Filter Topology

variable {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : PrimePlaces R} {s : Sample P G} (hs : s.OptimizerLaws)
  {W : R.N}

include hs

private lemma move (x : s.D.sub.sys.pred W) (z : TimeGroup G) :
    s.D.sub.incl (s.D.action.act z x) = s.act (R.ofN W) z (s.D.sub.incl x) :=
  (s.D.eval_incl _ _).symm.trans (hs.toAction.D_eval _ _)

private lemma prob (x : s.D.sub.sys.pred W) (J : CutTilt (Sb W)) :
    s.Problem (R.ofN W) ⊥ (s.D.sub.incl x) (J.refMap R.nGen.sub) where
  lower := hs.core_bot (R.neutral_ofN W)
  upper := (hs.toAction.D_mem _).mp x.2
  le := bot_le
  finite := by simp
  uses := by
    rw [CutTilt.uses_refMap]
    exact fun p _ => hs.core_clear (R.neutral_ofN W) (R.clear_sub_nGen _)

set_option backward.isDefEq.respectTransparency.types false in
theorem onClock : OnClock s.D where
  wins {W} x t := by
    have h := hs.core_topOpt (prob hs x []) t
    rw [CutTilt.refMap_nil, CutTilt.charges_nil, add_zero] at h
    have hy := (R.ofN W).degree.topOpt_mem (show ⊥ ≤ s.D.sub.incl x from bot_le) t
    exact ⟨⟨_, (hs.toAction.D_mem _).mpr h⟩, hy.1.2, hy.2.trans (Degree.optVal_bot ..)⟩
  score x z t := by
    rw [move hs]
    have p := prob hs x []
    have e := hs.reward_act p.upper p.uses z t
    simpa only [CutTilt.refMap_nil, Sample.actTilt, CutTilt.rescale_nil, CutTilt.charges_nil,
      add_zero] using e
  cap {W} x z t J := by
    have hc : s.act (R.ofN W) z ∘ R.nGen.sub = R.nGen.sub :=
      funext fun K => hs.act_clear (R.neutral_ofN W) (R.clear_sub_nGen K) z
    have e := hs.optVal_act (prob hs x J) z t
    rw [hs.toAction.act_bot (R.neutral_ofN W), Degree.optVal_bot, Degree.optVal_bot,
      Sample.actTilt, ← CutTilt.refMap_comp, hc, ← CutTilt.refMap_rescale,
      ← EReal.coe_mul, EReal.coe_eq_coe_iff] at e
    rw [move hs]
    exact e

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
