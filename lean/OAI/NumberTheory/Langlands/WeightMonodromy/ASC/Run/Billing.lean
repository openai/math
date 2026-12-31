module

import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.FlagOps

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench.Heat
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Billing the channels
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open MeasureTheory.Langlands Langlands

open Langlands.GaloisReciprocity

open _root_.MeasureTheory Set

theorem lovasz_cost {L : Type*} [CompleteLattice L] [Ranked L]
    (D : Degree L) (U : Score L) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : U.InRange (-a) b) :
    D.lovasz U + ↑(a * D.total : ℝ) =
      - eIntegral (volume.restrict (Ioc (-a) b)) (fun t => -D (U.ge t)) := by
  have hi : UpperIntegrable (D.layer U) volume :=
    D.admissible_of_bounded ⟨_, _, h⟩
  let c := (Ioc (-a) 0).indicator (fun _ => D.total)
  have hc : AddsTo volume c (a * D.total) := by
    simpa only [zero_sub, neg_neg] using
      (const_integral (neg_nonpos.mpr ha) D.total).indicator measurableSet_Ioc
  have eq :
      (Ioc (-a) b).indicator (fun t => -D (U.ge t)) =
        fun t => -(D.layer U t + ↑(c t)) := by
    funext t
    unfold Degree.layer
    rcases le_or_gt t (-a) with ht|ht
    · simp only [h.ge_eq_top ht, c, indicator, mem_Ioc, ht.not_gt, false_and, ite_false,
        ht.trans (neg_nonpos.mpr ha), ite_true, ← D.coe_total]
      simp only [EReal.coe_zero, add_zero, ← EReal.coe_sub, sub_self, neg_zero]
    rcases le_or_gt t 0 with h0|h0
    · simp only [c, indicator, mem_Ioc, ht, h0.trans hb, h0, and_self, ite_true,
        ← D.coe_total, EReal.sub_add_cancel]
    rcases le_or_gt t b with hu|hu
    · simp [c, indicator, ht, hu, h0.not_ge]
    · simp [c, indicator, hu.not_ge, h0.not_ge, h.ge_eq_bot hu]
  have ci := hc.integrable.upperIntegrable
  rw [Degree.lovasz, ← eIntegral_indicator measurableSet_Ioc, eq, (hi.add ci).eIntegral_neg,
    neg_neg, eIntegral_add hi ci, eIntegral_coe hc.integrable, hc.eq]

namespace Bench

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}
variable (j : Bench k E q)

theorem cost (U : (F.slot j.X).Flag P.full)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : U.InRange (-a) b)
    {c : ℝ} (hc : E.cost (-a) b U ≤ ↑c) :
    ↑(-c : ℝ) ≤ (E.degree j.X).lovasz U + ↑(a * (E.degree j.X).total : ℝ) := by
  rw [lovasz_cost _ _ ha hb h, EReal.coe_neg]
  exact EReal.neg_le_neg_iff.mpr hc

theorem trim_cost (U : (F.slot j.X).Flag P.full)
    {c : ℝ} (hc : E.cost (-k.R) k.R U ≤ ↑c) :
    ↑(-c : ℝ) ≤
      (E.degree j.X).lovasz (trim k.R U) + ↑(k.R * (E.degree j.X).total : ℝ) := by
  apply j.cost _ j.h.rpos.le j.h.rpos.le (trim_range _ j.h.rpos.le)
  apply le_trans _ hc
  exact (eIntegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono
    (fun t ht => congrArg _ (trim_ge _ ht)))).le

public theorem keep_cost :
    ↑(-k.price k.R 1 : ℝ) ≤
      (E.degree j.X).lovasz (trim k.R j.keep) + ↑(k.R * (E.degree j.X).total : ℝ) :=
  j.trim_cost _ ((j.h.wind.keep j.L (j.sp.cell.ok j.h.toTune) _
    (by linarith only [j.h.cap])).trans
      (EReal.coe_le_coe (j.sp.cell.price j.h.toTune j.h.rpos.le 1)))

public theorem keep'_cost :
    ↑(-(2*k.R * k.energy) : ℝ) ≤
      (E.degree j.X).lovasz (trim k.R j.keep') + ↑(k.R * (E.degree j.X).total : ℝ) := by
  apply j.trim_cost
  have hc := const_integral (neg_le_self j.h.rpos.le) k.energy
  rw [sub_neg_eq_add, ← two_mul] at hc
  rw [← hc.eq, ← eIntegral_coe hc.integrable]
  unfold Engine.cost
  apply eIntegral_mono
  intro t
  dsimp only
  rw [keep', Rack.ge_run, Screen.ge_play]
  exact (j.h.law.clear j.regular j.short t).trans (EReal.coe_le_coe j.energy)

theorem total : (E.degree j.X).total = -j.X.energy := by
  apply EReal.coe_eq_coe_iff.mp
  rw [Degree.coe_total, EReal.coe_neg, ← j.h.law.total j.regular j.short, Engine.fee, neg_neg]

public theorem echo_cost [Fintype K.G] :
    ↑(-k.power : ℝ) ≤
      (E.degree j.X).lovasz j.echo + ↑(k.ℓ * (E.degree j.X).total : ℝ) := by
  have bill := (j.flame.bill rfl).trans j.allowance
  have c := j.cost (E.full j.D j.X) (a := 0) le_rfl j.mass.le
    (by rw [neg_zero]; exact Rack.run_inRange _ _ j.flame.range)
    (by rw [neg_zero]; exact bill)
  rw [zero_mul, EReal.coe_zero, add_zero] at c
  rw [echo, Score2.toScore_scale, Degree.lovasz_scale _ _ j.gain_pos.le, total]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left c (EReal.coe_nonneg.mpr j.gain_pos.le)) le_rfl)
  rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
    mul_neg, mul_neg, ← neg_add, neg_le_neg_iff]
  exact add_le_add (mul_le_mul_of_nonneg_right j.gain_le j.h.allowance.le)
    (mul_le_mul_of_nonneg_left j.energy j.h.l.le)

public theorem safe : Discharge.Safe (E.degree j.X) P.dryPort := by
  intro d x h
  exact EReal.neg_le_neg_iff.mp (j.h.law.dry j.regular j.short d x h)

private theorem pay_shift {x y : EReal} {t : ℝ} (h : -y + ↑t ≤ -x) :
    x + ↑t ≤ y := by
  have h' := EReal.neg_le_neg_iff.mpr h
  rw [neg_neg, EReal.neg_add (Or.inr (EReal.coe_ne_top _))
    (Or.inr (EReal.coe_ne_bot _)), neg_neg] at h'
  exact (add_le_add h' le_rfl).trans_eq EReal.sub_add_cancel

public theorem pays : Discharge.Pays (E.degree j.X) j.left k.area := by
  intro x y
  have pair u v : -((E.degree j.X) u + (E.degree j.X) v) = E.fee u + E.fee v :=
    EReal.neg_add (Or.inr ((E.degree j.X).ne_top _)) (Or.inl ((E.degree j.X).ne_top _))
  apply pay_shift
  rw [pair, pair]
  apply le_trans _ (j.h.law.charges j.regular j.short _ _ (j.h.star j.sp.cell) x y)
  refine add_le_add le_rfl (EReal.coe_le_coe ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (j.area i) ((j.left i).gain_nonneg ..)

end Bench

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
