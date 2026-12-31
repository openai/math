module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.FoldGlide
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.BadgeSpan

/-!
# Folding the struts into a wrist
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Wheel G V} {B : Belt (Stage G)} {x : Stage G}

namespace Struts

variable (S : Struts J) {H K : Hinge G}

private def test (z : LieAlg G) (x) :=
  crank S.B S.slack x (angleAxis 1 z)

private lemma silk_test (z : LieAlg G) : Silk (S.test z) 0 :=
  (S.silk_slack.crank S.frame.silk).act silk_const

private lemma test_null (z : LieAlg G) :
    ∀ᶠ x in 𝓝 0, S.slack x = 0 → S.test z x = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr S.slack_nn] with x h e
  have m : IsLocalMin S.slack x := h.mono (fun _ n => e.trans_le n)
  rw [test,crank_apply,m.fderiv_eq_zero,zero_apply]

private lemma locks (a : Bends S.B S.a 0 1 H) (b : Bends S.B S.b 1 2 K) (u)
    (k : ∀ z, crank S.B (S.test z) 0 u = 0) :
    H ((u 1).2 - (u 0).2) = K ((u 2).2 - (u 1).2) := by
  obtain ⟨L,c⟩ := S.long.bends S.frame (by decide)
  refine ext_inner_right ℝ (fun z => ?_)
  specialize k z
  unfold test at k
  rw [crank_eval _ (S.silk_slack.crank S.frame.silk)] at k
  unfold slack at k
  rw [crank_sub₂ S.frame.silk (S.first.silk.add S.second.silk) S.long.silk,
    crank_add₂ S.frame.silk S.first.silk S.second.silk] at k
  simpa [a.two,b.two,c.two,← sub_eq_add_neg,sub_eq_zero] using k

private lemma locks2 (a : Bends S.B S.a 0 1 H) (b : Bends S.B S.b 1 2 K)
    (e : gap 0 1 • H = gap 1 2 • K) (u)
    (k : ∀ z, crank S.B (S.test z) 0 u = 0)
    (z : LieAlg G) (h : ∀ i, (u i).2 = ((refR i)⁻¹ ^ 2) • z) :
    (gap 0 1 • H) z = 0 := by
  have l := locks S a b u k
  have m := DFunLike.congr_fun e z
  rw [h,h,h,← sub_smul,← sub_smul,map_smul,map_smul] at l
  norm_num [gap,refR] at l m ⊢
  -- aH−bK=0; -3/4 H+5/36 K=0 gives (-1/3)H=0.
  linear_combination (norm:=module) (3:ℝ) • l - (5/2:ℝ) • m

variable [CompleteSpace V]

private lemma lock_tip (a : Bends S.B S.a 0 1 H) (b : Bends S.B S.b 1 2 K)
    (t : Badge J) : (gap 0 1 • H) t.tip = (gap 1 2 • K) t.tip := by
  obtain ⟨X,p⟩ := S.rolls a b t
  have k := locks S a b (X 0) (fun z =>
    (p.glide.tangent _ (silk_test S z) (test_null S z)).self_of_nhds S.slack_zero)
  rw [p.begin_eq] at k
  simp only [rise,← sub_smul,map_smul] at k
  apply neg_injective
  rwa [LinearMap.smul_apply,LinearMap.smul_apply,gap,gap,← neg_smul,← neg_smul,
    neg_sub,neg_sub]

private lemma lock_arm (a : Bends S.B S.a 0 1 H) (b : Bends S.B S.b 1 2 K)
    (e : gap 0 1 • H = gap 1 2 • K) (t s : Badge J) :
    let Q := gap 0 1 • H
    Q (s.arm Q t.tip - t.arm Q s.tip - ⁅t.tip,s.tip⁆) = 0 := by
  dsimp only
  obtain ⟨X,p⟩ := S.rolls a b t
  obtain ⟨Y,q⟩ := S.rolls a b s
  refine locks2 S a b e _ (fun z =>
    p.glide.curl q.glide S.frame.silk S.frame.at_zero S.slack_zero
      (silk_test S z) (test_null S z)) _ (fun i => ?_)
  rw [Pi.add_apply,Pi.sub_apply,Prod.snd_add,Prod.snd_sub,S.frame.curvature,
    p.begin_eq,q.begin_eq,q.along e,p.along e,Badge.arm_apply,Badge.arm_apply]
  simp only [rise,smul_lie,lie_smul,smul_smul]
  module

include S in
theorem folded [IsCompactLie G] [LieAlgebra.IsSimple ℝ (LieAlg G)]
    (n : J ≠ 0) : ∃ Q, Wrist J Q := by
  obtain ⟨H,a⟩ := S.first.bends S.frame (by decide)
  obtain ⟨K,b⟩ := S.second.bends S.frame (by decide)
  have e := badge_ext n (lock_tip S a b)
  exact ⟨_,a.sym.smul (by simp),lock_arm S a b e,S.first.charge S.frame yaw_one a⟩

end Struts

theorem fold : Fold :=
  fun _ n S => S.folded n

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
