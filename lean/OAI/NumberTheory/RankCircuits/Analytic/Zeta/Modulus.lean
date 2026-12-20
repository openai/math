module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Explicit

/-! Zero side continuity and RH modulus. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Set Filter

variable {K : Type*} [Field K] [NumberField K]

def RH (K : Type*) [Field K] [NumberField K] := ∀ w : Spectrum K, w.z.re = 1/2

variable [IsGalois ℚ K]

lemma waves_cont : ContinuousOn (waves K) Moments.I := by
  refine continuousOn_tsum ?_ ((summable_mass K).mul_left 2) (fun w _ hx ↦ w.norm_signal hx)
  intro w
  exact ((((Complex.continuous_ofReal_cpow_const w.strip.1).add
    (Complex.continuous_ofReal_cpow_const w.strip')).sub continuous_const |>.sub
    Complex.continuous_ofReal).div_const _).continuousOn

open Complex in
lemma phase_eq (z : ℂ) (t : ℝ) :
    (Real.exp t : ℂ)^z = exp (t*z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp]

open Real

lemma phase_mod {z : ℂ} (hp : 0 ≤ z.re) (hq : z.re ≤ 1)
    (u : ℝ) (hu : |u| ≤ 1) :
    ‖Complex.exp (u*z) - 1‖ ≤ 4 * min 1 (|u| * ‖z‖) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
  set v := (u:ℂ) * z
  rcases le_total ‖v‖ 1 with h | h
  · rw [min_eq_right h]
    cash [Complex.norm_exp_sub_one_le h, norm_nonneg v]

  · rw [min_eq_left h]
    apply (norm_sub_le ..).trans
    rw [Complex.norm_exp, norm_one]
    have hv : v.re ≤ 1 := by simp [v]; cash
    cash [exp_le_exp.mpr hv, exp_one_lt_d9]

lemma phase_sub (z : ℂ) (hp : 0 ≤ z.re) (hq : z.re ≤ 1)
    (t u : ℝ) (hu : |u| ≤ 1) :
    ‖(exp (t+u) : ℂ)^z - (exp t : ℂ)^z‖ ≤ exp (t*z.re) * (4 * min 1 (|u| * ‖z‖)) := by
  rw [phase_eq, phase_eq, Complex.ofReal_add, add_mul, Complex.exp_add,
    ← mul_sub_one]
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (phase_mod hp hq u hu) (exp_pos _).le

lemma signal_sub (rh : RH K) (w : Spectrum K) {t u : ℝ} (ht : t ≤ 0) (hu : |u| ≤ 1) :
    ‖w.signal (exp (t+u)) - w.signal (exp t)‖ ≤
      6 * exp (t/2) * (w.mass * min 1 (|u| * w.h)) := by
  let r := min 1 (|u| * w.h)
  have he (z : ℂ) (hp : 1/2 ≤ z.re) (hq : z.re ≤ 1) (hz : ‖z‖ ≤ w.h) :
      ‖(exp (t+u) : ℂ)^z - (exp t : ℂ)^z‖ ≤ exp (t/2) * (4 * r) := by
    refine (phase_sub z (by cash) hq t u hu).trans ?_
    unfold r
    gcongr
    cash
  have h₁ := he w.z (rh w).ge w.strip.2.le (by cash unfold [Spectrum.h])
  have h₂ := he (1-w.z) (by rw [Complex.sub_re, Complex.one_re, rh w]; norm_num)
    (by rw [Complex.sub_re, Complex.one_re, rh w]; norm_num)
    (by simpa [Spectrum.h] using norm_sub_le 1 w.z)
  have h₃ := he 1 (by norm_num) (by norm_num) (by simpa using w.h_one)
  simp only [Complex.cpow_one] at h₃
  rw [Spectrum.signal, Spectrum.signal, ← sub_div, norm_div,
    sub_sub_sub_comm, sub_sub_sub_cancel_right, add_sub_add_comm,
    norm_mul, norm_mul, Complex.norm_ofNat]
  have hp := norm_pos_iff.mpr w.ne
  have hq := norm_pos_iff.mpr w.one_sub_ne
  refine (div_le_div_of_nonneg_right (le_trans (norm_sub_le ..)
    (add_le_add (le_trans (norm_add_le ..) (add_le_add h₁ h₂)) h₃)) (by positivity)).trans ?_
  apply le_of_eq
  unfold r Spectrum.mass
  field_simp
  ring
lemma waves_sub (rh : RH K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t u : ℝ), 1 ≤ t → |u| ≤ exp (-t/2) →
      ‖waves K (exp (-t+u)) - waves K (exp (-t))‖ ≤ C * exp (-t) * (1+t)^2 := by
  obtain ⟨D,hD,h⟩ := weighted_mass K
  refine ⟨6 * exp 1 * D, by positivity, fun t u ht hu ↦ ?_⟩
  let a := 1 / (1+t)
  have ha : 0 < a := by cash unfold [a]
  have ha' : a ≤ 1 := by cash unfold [a]
  let r := exp (-t/2)
  have hr : 0 < r := exp_pos _
  have hr' : |u| ≤ 1 := hu.trans (exp_le_one_iff.mpr (by cash))
  have hx (x : ℝ) (hp : 0 < x) :
      min 1 (|u| * x) ≤ r * exp 1 * x^(1-a) := by
    calc
      _ ≤ min 1 (r*x) := by gcongr
      _ ≤ (r*x)^(1-a) := by
        rcases le_total 1 (r*x) with hl | hl
        · exact le_trans (min_le_left ..) (one_le_rpow hl (by cash))
        · exact le_trans (min_le_right ..) (self_le_rpow_of_le_one (by positivity) hl
            (by cash))
      _ ≤ _ := by
        rw [mul_rpow hr.le hp.le]
        gcongr
        unfold r
        rw [← exp_add, ← exp_mul, exp_le_exp]
        cash unfold [a]
  have hsum {v : ℝ} (hv : v ≤ 0) := waves_sum K ⟨(exp_pos v).le, exp_le_one_iff.mpr hv⟩
  refine le_of_tendsto ((hsum (v := -t+u) (by cash)).sub (hsum (v := -t) (by cash))).norm ?_
  filter_upwards with S
  apply le_trans (norm_sum_le ..)
  calc
    _ ≤ ∑ w ∈ S, (6*r*(r * exp 1)) * (w.mass * w.h^(1-a)) := by
      refine Finset.sum_le_sum fun w _ ↦ (signal_sub rh w (by cash) hr').trans ?_
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hx _ w.h_pos) w.mass_pos.le)
        (by positivity)).trans (le_of_eq (by unfold r; ring))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (h a ha ha' S) (by positivity)).trans (le_of_eq ?_)
      rw [show exp (-t) = r * r by unfold r; rw [← exp_add, add_halves]]
      simp only [a, div_pow, one_pow, div_one, div_div_eq_mul_div]
      ring

end OAI.NumberTheory.RankCircuits.Zeta
