module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Degree.OptCharges
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Local spectator estimate

Charged capacity on a product, targets only on the left, right-hand
cut of neutralizing degree. This is concentration from convolution.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open CategoryTheory.Langlands Probability.Langlands

open scoped Ac
open ArithmeticIntersections Arith MeasureTheory

variable {R : Arith} [R.Ambient] {A B : R.Bundle}

theorem cap_push {f : Mor A.gen B.gen} (hm : f.Monic)
    (hd : ∀ s, B.d (f.push s) = A.d s)
    (s : A.Cut) (J : CutTilt B.Cut) (t : ℝ) :
    (B.degree + J.charges).capacity (f.push s) t =
      (A.degree + (J.refMap f.pull).charges).capacity s t := by
  have hr (u) : (B.degree + J.charges).reward t (f.push u) =
      (A.degree + (J.refMap f.pull).charges).reward t u := by
    have rk' : rk (f.push u) = rk u := (len _).sb_push_monic hm u
    have charge : J.charge (f.push u) = (J.refMap f.pull).charge u := by
      induction J with
      | nil => rfl
      | cons p J ih => simp only [CutTilt.refMap_cons, CutTilt.charge_cons, Mor.gap_gc, ih]
    rw [Degree.add_charges_reward, Degree.add_charges_reward, Degree.reward, Degree.reward,
      charge, Bundle.degree_apply, Bundle.degree_apply, hd, rk']
  refine le_antisymm (Degree.capacity_le _ fun u hu => ?_)
    (Degree.capacity_le _ fun u hu => ?_)
  · have e : f.push (f.pull u) = u :=
      (f.push_pull u).trans (inf_eq_left.mpr (hu.trans (f.push_le_range _)))
    rw [← e, hr]
    exact Degree.reward_le_capacity _ _ (hm.push_le_push.mp (e.le.trans hu))
  · rw [← hr]
    exact Degree.reward_le_capacity _ _ (hm.push_le_push.mpr hu)

private theorem dev (B : R.Bundle) (c : ℝ) :
    (∫ t, |t - -c| ∂B.slope) = 2 * B.degree.capacity ⊤ c - (B.deg + c * B.rank) := by
  have hi : Integrable (fun t => t) B.slope := B.degree.hn_l1
  have hi' : Integrable (fun t => max (t - -c) 0) B.slope :=
    (hi.sub (integrable_const _)).sup (integrable_const 0)
  have e (x : ℝ) : |x| = 2 * max x 0 - x := by
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h, max_eq_right h, mul_zero, zero_sub]
    · rw [abs_of_nonneg h, max_eq_left h, two_mul, add_sub_cancel_right]
  simp_rw [e]
  have hit : Integrable (fun t => t - -c) B.slope := hi.sub (integrable_const _)
  rw [integral_sub (hi'.const_mul 2) hit, integral_const_mul,
    Degree.capacity_top, B.degree.profit_eq_callPayoff, callPayoff]
  have hm : (∫ t, t ∂B.slope) = B.deg := B.degree.mean_hn.trans B.degree_total
  have hr : B.slope.real Set.univ = B.rank := B.hn.law_real_univ.trans (Sb.rk_top _)
  rw [integral_sub hi (integrable_const _), integral_const, hr, hm, smul_eq_mul,
    mul_neg, sub_neg_eq_add, mul_comm B.rank]

theorem concentration [ChargeTensorAPI] (s : A.Cut) {v : B.Cut} (hv : B.Rational v)
    (J : CutTilt A.Cut) (t c e : ℝ) (he : (e : EReal) = B.degree.reward c v) :
    |((A.tensor B).degree + (J.refMap (tRight B.gen).sub).charges).capacity
        (s.tensor v) (t + c) -
      rk v * (A.degree + J.charges).capacity s t| ≤
      (2 * B.degree.capacity v c - e) * rk s := by
  let H := hv.subbundle
  have hm := (hv.ses.left A).short.monic
  have hp : (A.gen ◁ₐ v.incl).pull ∘ (tRight B.gen).sub = (tRight v.obj).sub := by
    funext u
    apply hm.push_injective
    have hr := (tLeft_exact A.gen).sub_range v.incl
    rw [Sb.range_incl] at hr
    change (A.gen ◁ₐ v.incl).push ((A.gen ◁ₐ v.incl).pull _) = _
    rw [Mor.push_pull, ← Sb.tensor_eq_push_right, Sb.tensor_eq_inf, hr]
    rfl
  have he' : e = H.deg + c * H.rank := by
    rw [Degree.reward, Bundle.degree_apply, hv.d_eq_subbundle, ← EReal.coe_add] at he
    exact EReal.coe_eq_coe_iff.mp he
  rw [Sb.tensor_eq_push_right, cap_push hm (hv.ses.left A).d_push,
    ← CutTilt.refMap_comp, hp, he', hv.capacity_eq]
  have := ((A.tensorLaw_left H).charges J).concentration s (t+c) (-c)
  rw [add_neg_cancel_right, Sb.rk_top, dev H] at this
  exact this

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
