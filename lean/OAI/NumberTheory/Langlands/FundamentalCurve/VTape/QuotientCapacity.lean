module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-! Capacities along short exact sequences. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open Probability.Langlands

open ArithmeticIntersections Arith MeasureTheory
open scoped Ac

variable {R : Arith} [Compatible R]
  {A B C : R.Bundle} {i : Mor A.gen B.gen} {p : Mor B.gen C.gen}
  (h : Bundle.SES A B C i p)

include h

lemma reward_pull (u : ℝ) (V : C.Cut) :
    B.degree.reward u (p.pull V) =
      C.degree.reward u V + ↑(A.deg + u*rk p.ker) := by
  have hr : rk (p.pull V) = rk V + rk p.ker := by
    simp only [Sb.rk_eq, Length.sb_pull, h.short.epic.range, inf_top_eq]
  rw [Degree.reward, Degree.reward, hr]
  change B.d _ + _ = C.d _ + _ + _
  rw [h.d_pull, mul_add, EReal.coe_add, EReal.coe_add]
  ac_rfl

lemma reward_cross (u : ℝ) (U : B.Cut) (V : C.Cut) :
    B.degree.reward u U + C.degree.reward u V ≤
      B.degree.reward u (U ⊓ p.pull V) + C.degree.reward u (p.push U ⊔ V) := by
  rw [← (EReal.addLECancellable_coe (A.deg + u*rk p.ker)).add_le_add_iff_right,
    add_assoc, ← reward_pull h, add_assoc, ← reward_pull h, p.pull_sup_push]
  conv_rhs => rw [add_comm]
  exact B.degree.reward_supermod u U (p.pull V)

lemma reward_exact (u : ℝ) (U : B.Cut) :
    B.degree.reward u U ≤
      B.degree.reward u (U ⊓ p.ker) + C.degree.reward u (p.push U) := by
  simpa only [Degree.reward_bot, add_zero, sup_bot_eq, Mor.pull_bot]
    using reward_cross h u U ⊥

lemma capacity_exact (u : ℝ) (X : B.Cut) :
    B.degree.capacity X u ≤
      B.degree.capacity (X ⊓ p.ker) u + C.degree.capacity (p.push X) u := by
  apply B.degree.capacity_le
  intro U hU
  rw [EReal.coe_add]
  exact (reward_exact h u U).trans (add_le_add
    (B.degree.reward_le_capacity _ (inf_le_inf hU le_rfl))
    (C.degree.reward_le_capacity _ (p.push_mono hU)))

lemma capacity_cross {v u : ℝ} (hle : u ≤ v)
    {X : B.Cut} (hd : X ⊓ p.ker = ⊥) (Y : C.Cut) :
    B.degree.capacity X v + C.degree.capacity Y u ≤
      B.degree.capacity (X ⊓ p.pull Y) u + C.degree.capacity (p.push X ⊔ Y) v := by
  rw [← le_sub_iff_add_le]
  refine B.degree.capacity_le_of_forall fun U hU d hd' => ?_
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  refine C.degree.capacity_le_of_forall fun V hV e he => ?_
  rw [le_sub_iff_add_le', ← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, EReal.coe_add]
  refine le_trans (b := B.degree.reward v U + C.degree.reward u V)
    (add_le_add (add_le_add hd' le_rfl) (add_le_add he le_rfl)) ?_
  rw [EReal.coe_add]
  refine le_trans ?_ (add_le_add
    (B.degree.reward_le_capacity _ (inf_le_inf hU (p.pull_mono hV)))
    (C.degree.reward_le_capacity _ (sup_le_sup (p.push_mono hU) hV)))
  rw [B.degree.reward_shift v u, C.degree.reward_shift v u, add_right_comm, ← add_assoc]
  refine add_le_add (reward_cross h u U V) (EReal.coe_le_coe ?_)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hle)
  apply le_trans _ (rk_mono le_sup_left)
  have hbot : U ⊓ p.ker = ⊥ := bot_unique ((inf_le_inf hU le_rfl).trans hd.le)
  rw [Sb.rk_eq, Sb.rk_eq, ← Length.sb_push_add _ p U, hbot, Length.sb_bot, add_zero]

lemma quotient_profit (hn : B.Neutral) : C.degree.profit 0 ≤ -A.deg := by
  rw [← neg_zero, ← Degree.capacity_top]
  apply C.degree.capacity_le
  intro V _
  have hp := hn.nonpos (p.pull V)
  rw [h.d_pull] at hp
  simp only [Degree.reward, zero_mul, EReal.coe_zero, add_zero]
  rw [← zero_sub, EReal.coe_sub, EReal.coe_zero,
    EReal.le_sub_iff_add_le (by simp) (by simp)]
  rwa [add_comm]

omit h

lemma capacity_cyl_le [ChargeTensorAPI] {R : Arith} [Ambient R]
    {B : R.Bundle} (hn : B.Neutral) (X : B.Cut) (C : R.Bundle)
    {u : ℝ} (hu : 0 ≤ u) :
    (B.tensor C).degree.capacity ((tRight _).sub X) u ≤
      rk X * (C.degree.profit 0 + C.rank * u) := by
  have hl : C.degree.profit (-u) ≤ C.degree.profit 0 + C.rank * u := by
    have := C.degree.capacity_sub_le ⊤ hu
    rw [Degree.capacity_top, Degree.capacity_top, neg_zero, sub_le_iff_le_add',
      sub_zero, mul_comm u, Sb.rk_top] at this
    exact this
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (rk_nonneg _))
  rw [B.capacity_tRight, C.degree.profit_eq_callPayoff, callPayoff, ← integral_const_mul]
  have hi : Integrable (fun t => t) C.slope := C.degree.hn_l1
  refine integral_mono (B.degree.integrable_capacity X u hi)
    (((hi.sub (integrable_const (-u))).sup (integrable_const 0)).const_mul (rk X)) ?_
  intro t
  apply B.degree.capacity_le_of_forall
  intro Y hy d hd
  have : d ≤ 0 := by exact_mod_cast hd.trans (hn.nonpos Y)
  apply le_trans (add_le_of_nonpos_left this)
  change (u + t) * rk Y ≤ rk X * max (t - -u) 0
  rw [mul_comm (rk X), sub_neg_eq_add, add_comm t]
  exact mul_le_mul (le_max_left ..) (rk_mono hy) (rk_nonneg _) (le_max_right ..)

lemma slope_dev {R : Arith} [Coherent R] (E : R.Bundle) (r : ℝ) :
    (∫ t, |t-r| ∂E.slope) =
      2 * E.degree.profit r - (E.deg - E.rank*r) := by
  have hi : Integrable (fun t => t) E.slope := E.degree.hn_l1
  have hi' : Integrable (fun t => t-r) E.slope := hi.sub (integrable_const _)
  have hi'' : Integrable (fun t => max (t-r) 0) E.slope := hi'.sup (integrable_const 0)
  have e (x : ℝ) : |x| = 2 * max x 0 - x := by
    rcases le_total x 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, mul_zero, zero_sub]
    · rw [abs_of_nonneg h, max_eq_left h, two_mul, add_sub_cancel_right]
  have hm : (∫ t, t ∂E.slope) = E.deg := E.degree.mean_hn.trans E.degree_total
  have hr : E.slope.real Set.univ = E.rank :=
    E.degree.hn.law_real_univ.trans (Sb.rk_top _)
  simp_rw [e]
  rw [integral_sub (hi''.const_mul 2) hi', integral_const_mul, integral_sub hi (integrable_const _),
    hm, integral_const, hr, smul_eq_mul, E.degree.profit_eq_callPayoff]
  rfl

lemma capacity_tensor_flat {R : Arith} [ChargeTensorAPI] [Ambient R]
    {A B : R.Bundle} (X : A.Cut) {Y : B.Cut} {r : ℝ}
    (hc : B.degree.capacity Y r = 0) (hd : B.d Y = ↑(-(r * rk Y))) (u : ℝ) :
    (A.tensor B).degree.capacity (X.tensor Y) u =
      rk Y * A.degree.capacity X (u-r) := by
  have hy : B.Rational Y := Bundle.d_ne_bot.mp (by rw [hd]; exact EReal.coe_ne_bot _)
  rw [hy.capacity_eq, Degree.capacity_top] at hc
  rw [hy.d_eq_subbundle, EReal.coe_eq_coe_iff] at hd
  have hz : (∫ t, |t - -r| ∂hy.subbundle.degree.hn.law) = 0 := by
    rw [show hy.subbundle.degree.hn.law = hy.subbundle.slope from rfl,
      slope_dev, hc, hd, show hy.subbundle.rank = rk Y from rfl]
    ring
  rw [hy.capacity_tensor']
  have := A.degree.concentration_capacity hy.subbundle.degree X u (-r)
  rw [hz, zero_mul, abs_nonpos_iff, sub_eq_zero, Sb.rk_top] at this
  exact this

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [TensorExact C] {X Y Z : C}

lemma ker_on_right (X : C) (p : Mor Y Z) :
    (X ◁ₐ p).ker = (tLeft X).sub p.ker :=
  ((tLeft_exact X).sub_ker p).symm

lemma ker_proj_right (X : C) (J : Sb Y) :
    (X ◁ₐ J.proj).ker = (tLeft X).sub J := by
  rw [ker_on_right, Sb.ker_proj]

lemma pull_right_cyl {p : Mor Y Z} (hp : p.Epic) (U : Sb X) :
    (X ◁ₐ p).pull ((tRight Z).sub U) = U.boxPlus p.ker := by
  have he : (X ◁ₐ p).push ((tRight Y).sub U) = (tRight Z).sub U := by
    rw [← Sb.tensor_top, Sb.push_tensor, Mor.aid_push, Mor.push_top,
      hp.range, Sb.tensor_top]
  rw [← he, Mor.pull_push, ker_on_right, Sb.boxPlus]

lemma pull_proj_cyl (U : Sb X) (J : Sb Y) :
    (X ◁ₐ J.proj).pull ((tRight _).sub U) = U.boxPlus J := by
  rw [pull_right_cyl J.proj_epic, Sb.ker_proj]

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
