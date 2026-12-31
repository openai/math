module

public import OAI.Optimization.Langlands.Thermal.Pulse
public import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Rebate on the small window

Measure savings from optimized cuts relative to endpoint prices,
on the scale price divided by temperature.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}

theorem continuous_profit {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L) :
    Continuous D.profit :=
  LipschitzWith.continuous (K := ⟨rk (⊤:L), rk_nonneg _⟩)
    (LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, mul_comm]
      exact D.abs_profit_sub_le x y)

namespace Fresh

variable {P : Probe.{u} C} {A B : Weather.{u} C} (H : Fresh P A B)

abbrev leanLegs (c) := H.sail c P.legs

def rebate (c : ℝ) (n) (z : ℝ) (x : B.L n) : ℝ :=
  C.τ / air c n * ((H.leanLegs c n).price (air c n*z) ⊥ -
    (H.leanLegs c n).price (air c n*z) x)

variable {c : ℝ} (hc : 0 < c) {z : ℕ → ℝ} {w : ℝ} (hz : Tendsto z sky (𝓝 w))
include hc hz

theorem lim_surcharge (x : B.Rep) :
    Tendsto (fun n => H.rebate c n (z n) (x.val n) - H.gain c P.legs n (x.val n))
      sky (𝓝 (-(w * rk (B.cls x)))) := by
  have u := lim_exp_sub (lim_air c) (fun n => (air_pos hc n).ne') (hz.div_const C.r)
  have v := lim_exp_sub (lim_air c) (fun n => (air_pos hc n).ne') (hz.neg.div_const C.θ)
  have t := ((v.mul (H.lim_out hc P.legs x.val)).sub
    (u.mul (H.lim_sail hc P.legs none x.val))).const_mul C.τ
  have r (m : ℝ) : C.τ * (-w/C.θ*m - w/C.r*m) = -(w*m) := by
    unfold Climate.τ
    have := C.rpos
    have := C.θpos
    field_simp
    linear_combination -w*m*C.θr
  rw [B.balance_rep, r] at t
  rw [B.rk_cls]
  refine t.congr fun n => ?_
  rw [rebate, Legs.price_bot, Legs.price, gain, Legs.gap]
  unfold leanLegs
  rw [mul_div_assoc, ← mul_neg, mul_div_assoc]
  ring

theorem winners_rep (x : B.Seq)
    (h : ∀ n, (H.leanLegs c n).Wins (air c n * z n) (x n)) : B.deficit x = 0 := by
  refine le_antisymm (sub_nonpos.mpr ?_) (B.deficit_nonneg x)
  have u := ((lim_air c).mul hz).div_const C.r
  have v := ((lim_air c).mul hz).neg.div_const C.θ
  have g := u.rexp.mul (H.lim_sail hc P.legs none x)
  have k := v.rexp.mul (H.lim_out hc P.legs x)
  rw [zero_mul, zero_div, Real.exp_zero, one_mul] at g
  rw [zero_mul, neg_zero, zero_div, Real.exp_zero, one_mul] at k
  refine le_of_tendsto_of_tendsto' g k (fun n => ?_)
  have t := h n ⊥
  rw [Legs.price_bot, Legs.price] at t
  unfold leanLegs at t
  linarith

theorem rebate_le (x : B.Rep) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n in sky, H.rebate c n (z n) (x.val n) ≤ (H.degree hc P.legs).profit (z n) + q := by
  have t := esc_add (H.lim_surcharge hc hz x) (B.lim_taste (H.gain c P.legs) x)
  simp only [sub_add_cancel] at t
  have u := ((continuous_profit (H.degree hc P.legs)).tendsto _ |>.comp hz).add_const q
  refine (t.eventually_lt (EReal.tendsto_coe.mpr u) ?_).mono (fun n h => (EReal.coe_lt_coe_iff.mp h).le)
  rw [EReal.coe_neg, add_comm]
  exact lt_of_le_of_lt ((add_le_add (B.taste_le ..) le_rfl).trans
    ((H.degree hc P.legs).net_le_profit w _)) (EReal.coe_lt_coe (lt_add_of_pos_right _ hq))

theorem lim_rebate_top : Tendsto (fun n => H.rebate c n (z n) ⊤) sky (𝓝 (-w)) := by
  have g : Tendsto (fun n => H.gain c P.legs n ⊤) sky (𝓝 0) := by
    simp_rw [H.gain_eq hc]
    have t := (H.lim_rise hc P.legs ⊤).add (B.lim_gap_top_div.neg.const_mul (C.τ / c))
    rw [B.cls_top, H.probe_lift hc, neg_zero, mul_zero, add_zero] at t
    exact t
  have d := (H.lim_surcharge hc hz ⊤).add g
  rw [B.cls_top, show rk (⊤: B.Cut) = 1 from B.lens.norm, mul_one, add_zero] at d
  exact d.congr (fun _ => sub_add_cancel ..)

omit hz hc

def baseline (c n) :=
  C.tent 0 ((H.leanLegs c n).μ none ⊤) ((H.leanLegs c n).out ⊤)

def saving (c : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  C.τ / air c n * (H.baseline c n (air c n*z) - (H.leanLegs c n).low (air c n*z))

include hc

theorem saving_le {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n in sky, ∀ z ∈ P.box, H.saving c n z ≤
      (H.degree hc P.legs).profit z + min z 0 + q := by
  have : Nonempty P.box := ⟨⟨0, by constructor <;> linarith [P.bpos]⟩⟩
  suffices ∀ᶠ n in sky, ∀ z : P.box, H.saving c n z ≤
      (H.degree hc P.legs).profit z + min (z:ℝ) 0 + q from
    this.mono (fun n h z hz => h ⟨z, hz⟩)
  refine UFrame.omega.eventually_forall.mpr fun y => ?_
  let z n := (y n).val
  change ∀ᶠ n in sky, H.saving c n (z n) ≤
    (H.degree hc P.legs).profit (z n) + min (z n) 0 + q
  have hz := sky_compact (s := P.box) (f := z) isCompact_Icc (.of_forall fun n => (y n).prop)
  choose x h using fun n => (H.leanLegs c n).exists_wins (air c n * z n)
  have t := (hz.neg.sub_const (q/2)).eventually_lt (H.lim_rebate_top hc hz)
    (sub_lt_self _ (by positivity))
  filter_upwards [t, H.rebate_le hc hz ⟨x, H.winners_rep hc hz x h⟩ (half_pos hq)] with n b e
  change H.rebate c n (z n) (x n) ≤ _ at e
  unfold rebate at b e
  rw [saving, baseline, Climate.tent, ← (h n).price_eq]
  have r : air c n * z n ≤ 0 ↔ z n ≤ 0 :=
    smul_nonpos_iff_nonpos_of_pos_left (air_pos hc n)
  simp only [r]
  split
  · next d =>
      rw [min_eq_left d, ← Legs.price_top]
      linear_combination b + e
  · next d =>
      rw [min_eq_right (le_of_not_ge d), ← Legs.price_bot]
      linarith

end Fresh
end OAI.Optimization.Langlands.Thermal
