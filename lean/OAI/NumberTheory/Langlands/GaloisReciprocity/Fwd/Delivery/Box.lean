module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Ledger
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Scalar slot bills

Ranks and scalar price, and the bills for boxes themselves.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {U : Set Nat.Primes} {B : Box L} {w : ℝ} {p : Nat.Primes} {a b : ℝ}

lemma postage_pos (hL : L ≤ 0.54) (B : Box L) : 0 < Real.log (2 / B.band.len) :=
  Real.log_pos ((one_lt_div B.band.len_pos).mpr
    (lt_of_le_of_lt (B.band.len_le.trans hL) (by norm_num)))

lemma tariff_pos (hL : L ≤ 0.54) (B : Box L) (hw : 0 ≤ w) : 0 < tariff w B :=
  mul_pos (mul_pos B.mass_pos B.band.lower_pos)
    (add_pos_of_nonneg_of_pos hw (mul_pos B.pos (postage_pos hL B)))

lemma moment_le (B : Box L) :
    B.moment ≤ Real.exp L * (B.mass * B.band.lower) := by
  have a : (1-B.band.len) * B.band.upper ≤ B.band.lower := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-B.band.len)) B.band.upper_pos.le
    rw [sub_eq_add_neg, add_comm]
    simpa only [FBand.lower, FBand.upper, ← Real.exp_add, FBand.len, neg_sub, sub_add_cancel] using this
  have b : B.band.upper ≤ Real.exp L * B.band.lower := by
    rw [FBand.lower, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [B.band.short])
  calc
    _ ≤ B.age * (B.band.len * B.band.upper) :=
      mul_le_mul_of_nonneg_left (by unfold FBand.moment; linarith) B.pos.le
    _ ≤ B.age * (B.band.len * (Real.exp L * B.band.lower)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b B.band.len_pos.le) B.pos.le
    _ = _ := by unfold Box.mass; ring

variable (h : t.Valid)
include h

lemma monic_ev (hb : B.mass < w) : (t.evG B w).Monic :=
  (Arith.Bundle.monic_map_iff ..).mpr (h.ev_sat hb).monic

lemma rk_ev (hb : B.mass < w) (X) : rk ((t.evG B w).push X) = rk X :=
  (len _).sb_push_monic (monic_ev h hb) X

lemma d_ev (hb : B.mass < w) (X) :
    (t.T w).d ((t.evG B w).push X) = (t.S B w).d X :=
  (t.S B w).d_push_sat (t.T w) (h.ev_sat hb) X

lemma rk_box (hb : B.mass < w) :
    rk (box t w B) = t.mult * B.mass := by
  rw [box, ← Mor.push_top, rk_ev h hb, Sb.rk_top]
  exact h.rankS B w

lemma rk_wet_box (hb : B.mass < w) (p) (hab : a ≤ b) :
    rk (P.sp p a b (t.T w) (box t w B)) = (b-a) * (t.mult * B.mass) := by
  rw [rk_sp h.places p hab, rk_box h hb]

lemma price_box : ∃ C : ℝ, 0 < C ∧ ∀ {w} {B : Box L}, B.mass < w →
    Paid _ (box t w B) (C * tariff w B) := by
  obtain ⟨c,hc⟩ := h.price
  let d := max 1 c
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hm := h.mult_pos
  refine ⟨t.mult * Real.exp L * d, by positivity, ?_⟩
  intro w B hb
  have hw := B.mass_pos.trans hb
  have ha := mul_pos B.pos (postage_pos h.short B)
  rw [Paid, box, ← Mor.push_top, d_ev h hb, Arith.Bundle.d_top,
    ← EReal.coe_neg, EReal.coe_le_coe_iff]

  refine (hc B w).trans ?_
  let z := B.age * Real.log (2 / B.band.len)
  calc
    _ ≤ t.mult * B.moment * (d * (w + z)) := by
      rw [mul_assoc c, mul_add d]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (le_mul_of_one_le_left hw.le (le_max_left ..))
          (mul_le_mul_of_nonneg_right (le_max_right ..) ha.le))
        (mul_nonneg hm.le B.moment_pos.le)
    _ ≤ t.mult * (Real.exp L * (B.mass * B.band.lower)) * (d * (w + z)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (moment_le B) hm.le)
        (mul_nonneg hd.le (add_nonneg hw.le ha.le))
    _ = _ := by unfold tariff z; ring

lemma bill_box :
    Bill t U (box t) (fun w B p a b => P.sp p a b (t.T w) (box t w B)) := by
  intro ε he
  obtain ⟨C,hC,hx⟩ := price_box h
  refine ⟨C,hC,?_⟩
  intro w B hb p _ a b hab
  have hc := mul_pos hC (tariff_pos h.short B (B.mass_pos.trans hb).le)
  have hg := mul_pos he B.mass_pos
  exact ⟨_, le_rfl, by rw [rdist_self]; exact hg.le, hx hb,
    by rw [rdist_self]; exact (add_pos (mul_pos (sub_pos.mpr hab) hg) hc).le⟩

lemma bill_bot : Bill t U (fun _ _ => ⊥) (fun _ _ _ _ _ => ⊥) := by
  intro ε he
  refine ⟨1, zero_lt_one, ?_⟩
  intro w B hb p _ a b hab
  have := h.places.spec (mem_univ p)
  have hc := mul_pos zero_lt_one (tariff_pos h.short B (B.mass_pos.trans hb).le)
  have hg := mul_pos he B.mass_pos
  refine ⟨⊥, bot_le, by rw [rdist_self]; exact hg.le, ?_, ?_⟩
  · rw [Paid, Arith.Bundle.d_bot, neg_zero]; exact_mod_cast hc.le
  · rw [PrimePlaces.sp, Arith.Specialization.sp_bot, rdist_self]
    exact (add_pos (mul_pos (sub_pos.mpr hab) hg) hc).le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery
