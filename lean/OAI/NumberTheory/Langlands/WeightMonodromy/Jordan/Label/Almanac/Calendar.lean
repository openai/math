module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Scale
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Two-scale calendar

Widths at least T^1024 and steps separated despite critical tilt schedules.
Shared tap parameter M within both sparse envelopes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real

open Filter

variable (b : Base)

lemma big_ge (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le

lemma plenty_eventually : ∀ᶠ t in atTop, Plenty b t := by
  have hr (x : ℝ) : ∀ᶠ t in atTop, x ≤ R t := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with t hx ht
    exact le_trans hx (t_le_r ht)
  filter_upwards [eventually_ge_atTop 1000, eventually_ge_atTop D, hr (span b),
    hr (exp (span b)), hr (L b), hr (cuts b), hr (2 * b.K.d), hr (2 * b.K.d * L b)]
    with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

private lemma y_poly {n : ℕ} (hne : n ≠ 0) :
    Y b n ≤ (n : ℝ) ^ (b.p.val * D) := by
  have : (b.p.val : ℝ) ≤ 2 ^ b.p.val := by exact_mod_cast big_ge b.p.val
  rw [y_eq, critical]
  calc
    _ ≤ ((2:ℝ) ^ b.p.val) ^ (D * Nat.log 2 n) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) this _
    _ ≤ _ := by
      rw [← pow_mul, ← mul_assoc, mul_comm _ (Nat.log 2 n), pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 hne

private lemma y_eventually : ∀ᶠ n in atTop, Y b n ≤ ((2 ^ n : ℕ) : ℝ) := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ)
    (b.p.val * D) (show (1:ℝ) < 2 by norm_num)).bound one_pos
  filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
  apply (y_poly b hpos.ne').trans
  simpa using hn

private lemma tap_eventually : ∀ᶠ n in atTop, T (2^n) ^ 4096 ≤ exp (T n) := by
  let k : ℕ := 128 * 20 * 4096
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with n hk hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have le : ↑(n * k) ≤ T n := by
    rw [Nat.cast_mul, T, R, ← pow_mul]
    exact le_trans (show (n : ℝ) * k ≤ (n:ℝ)^2 by rw [sq]; gcongr)
      (pow_le_pow_right₀ hn' (by decide))
  refine le_trans ?_ (exp_le_exp.mpr le)
  rw [T, R, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [← mul_assoc 128, ← mul_one (↑(n*k) : ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _

private lemma scale_mk {b : Base} {t : ℕ} {H M : ℝ} (p : Plenty b t)
    (lo : T t ^ 1024 ≤ H) (hi : H ≤ T t ^ 2048)
    (taps : T t ^ 4096 ≤ M) (ceiling : M ≤ exp (T t)) :
    Scale b t H M :=
  ⟨p, ⟨lo,
    hi.trans ((pow_le_pow_right₀ p.T_one (by decide)).trans (taps.trans ceiling)),
    le_trans (le_self_pow₀ p.T_one (by decide)) taps, ceiling⟩, hi, taps⟩

theorem schedule :
    ∀ᶠ n in atTop, ∃ (N : ℕ) (h M : ℝ),
      Scale b n h M ∧ Scale b (2^n) (N*h) M ∧ Y b n ≤ T (2^n) := by
  have big : Tendsto (fun n : ℕ => (2^n : ℕ)) atTop atTop :=
    tendsto_atTop_mono big_ge tendsto_id
  filter_upwards [plenty_eventually b, big.eventually (plenty_eventually b),
    y_eventually b, tap_eventually] with n p q hyp tap
  let s := 2 ^ n
  let N := ((s ^ 128) ^ 20) ^ 1024
  have le : T n ≤ T s := T_mono (big_ge _)
  refine ⟨N, T n ^ 1024, T s ^ 4096, ?_, ?_, hyp.trans (q.t_le.trans q.r_le)⟩
  · exact scale_mk p le_rfl (pow_le_pow_right₀ p.T_one (by decide))
      (pow_le_pow_left₀ p.T_pos.le le _) tap
  · have : (N : ℝ) = T s ^ 1024 := by simp only [N, T, R, Nat.cast_pow]
    rw [this]
    refine scale_mk q ?_ ?_ le_rfl (tap.trans (exp_le_exp.mpr le))
    · exact le_mul_of_one_le_right (pow_nonneg q.T_pos.le _) (one_le_pow₀ p.T_one)
    · rw [show 2048 = 1024 + 1024 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.T_pos.le le _)
        (pow_nonneg q.T_pos.le _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
