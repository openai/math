module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Modes
import Mathlib.Data.Int.Log

/-!
# Taylor mode schedules: bounds

Results of `Modes`; outside TR. See there re credit/prior parallels.
Rounding via Mathlib (base-general since shared between *Arithmetic estimates* and *p-adic Schanuel*).
-/

public section

namespace OAI.NumberTheory.Transcendence

open Filter Topology

namespace PeriodBounds.HodgeBounds.Lift

theorem count_bound {L : ℕ} (hL : 1 < L) {x : ℝ} (hx : 1 ≤ x) :
    x ≤ count L x ∧ count L x < L * x := by
  have hp : 0 < (L : ℝ) := by positivity
  rw [count, ite_eq_left hL, Nat.cast_pow, ← zpow_natCast,
    ← Int.clog_of_one_le_right L hx, ← div_lt_iff₀' hp,
    div_eq_mul_inv, ← zpow_sub_one₀ hp.ne']
  exact ⟨Int.self_le_zpow_clog hL _, Int.zpow_pred_clog_lt_self hL (by positivity)⟩

theorem lambda_mul_top (n : ℕ) :
    Tendsto (fun B => lambda n B * B) atTop atTop := by
  apply (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    |>.atTop_div_const (show 0 < (√2)^n by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0] with B h
  dsimp only [Function.comp_apply]
  rw [lambda_eq]
  field_simp
  exact Real.sq_sqrt (by positivity)

theorem amp_div_lambda_top (n : ℕ) {amp : ℝ} (h : 0 < amp) :
    Tendsto (fun B => amp / lambda n B) atTop atTop := by
  simp_rw [lambda, div_inv_eq_mul]
  exact (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))).const_mul_atTop h

theorem capped_schedule {L : ℕ} (hL : 1 < L) {amp : ℝ} (ha : 0 < amp) (n : ℕ) :
    Schedule L amp n (fun B => capped L B (amp / lambda n B)) := by
  let d := fun B => capped L B (amp / lambda n B)
  have h := amp_div_lambda_top n ha
  have w : ∀ᶠ B in atTop, amp / lambda n B ≤ d B ∧ d B < L * amp / lambda n B := by
    filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_ge_atTop 1),
      (lambda_mul_top n).eventually (eventually_ge_atTop (L * amp))]
      with B hB h' hlarge
    obtain ⟨hl,hu⟩ := count_bound hL h'
    rw [← mul_div_assoc] at hu
    have hub := hu.le.trans ((div_le_iff₀' (lambda_pos n hB)).mpr hlarge)
    dsimp only [d]
    rw [capped, ite_eq_right (not_lt.mpr (by exact_mod_cast hub))]
    exact ⟨hl, hu⟩
  have topR : Tendsto (fun B => (d B : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ (w.mono fun _ e => e.1) h
  have litt : Tendsto (fun B => (d B : ℝ) / B) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((lambda_mul_top n).const_div_atTop (L * amp)) (Eventually.of_forall ?_) ?_
    · intro B
      positivity
    · filter_upwards [w] with B hw
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hw.2.le (by positivity)
  refine ⟨ha, fun B => capped_pos .., fun B => capped_power .., ?_, w,
    tendsto_natCast_atTop_iff.mp topR, litt, ?_⟩
  · filter_upwards [w, eventually_gt_atTop 0] with B hw hB
    rwa [← div_le_iff₀' (lambda_pos n hB), ← lt_div_iff₀' (lambda_pos n hB)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds litt ?_ ?_
    · filter_upwards [topR.eventually (eventually_ge_atTop 1)] with B hB
      exact div_nonneg (Real.log_nonneg hB) (by positivity)
    · exact .of_forall fun B => div_le_div_of_nonneg_right (Real.log_le_self (by positivity))
        (by positivity)

theorem tones_schedule : ToneSchedules :=
  fun _ _ hk he n =>
    capped_schedule (by decide) (mul_pos he (Real.sqrt_pos_of_pos (Real.log_pos hk))) n

end PeriodBounds.HodgeBounds.Lift

namespace LocalEstimates.Skiff
open PeriodBounds HodgeBounds.Lift

theorem pipes_schedule : PipeSchedules :=
  fun _ hl _ hk n =>
    capped_schedule hl (div_pos (signal_pos hk 0) (pow_pos (zero_lt_one.trans hk) _)) n

end LocalEstimates.Skiff
end OAI.NumberTheory.Transcendence
