module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Basic moment integrals. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta.Moments


open Real Set MeasureTheory

lemma pow (n m : ℕ) :
    Moment n (fun x : ℝ ↦ x^m) (((n:ℝ)+2)*((n:ℝ)+1)/(n+m+1)) where
  cont := by fun_prop
  val := by
    simp [← pow_add, integral_pow, div_eq_mul_inv]

lemma unit (n : ℕ) : Moment n (fun _ ↦ (1 : ℝ)) (n+2) := by
  simpa [mul_div_cancel_right₀ _ (show ((n : ℝ)+1) ≠ 0 by positivity)] using pow n 0

lemma linear (n : ℕ) : Moment n (fun x ↦ (x : ℝ)) (n+1) := by
  simpa using ((pow n 1).reval (b := (n:ℝ)+1) (by push_cast; cash))

lemma line (n : ℕ) : Moment n (fun x ↦ (1-x : ℝ)) 1 :=
  ((unit n).sub (linear n)).reval (by cash)

private lemma continuous_power_log (n : ℕ) (hn : 0 < n) :
    Continuous (fun x : ℝ ↦ x^n * log x) := by
  cases n with
  | zero => cases hn
  | succ n =>
    simp only [pow_succ, mul_assoc]
    exact (continuous_id'.pow n).mul continuous_mul_log

private lemma integral_power_log (n : ℕ) (hn : 0 < n) :
    ∫ x in (0:ℝ)..1, x^n * log x = -1/(n+1 : ℝ)^2 := by
  have hd (x) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun x ↦ x^(n+1) * log x)
      ((n+1 : ℝ) * (x^n * log x) + x^n) x := by
    refine ((hasDerivAt_pow (n+1) x).mul (Real.hasDerivAt_log hx.1.ne')).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    cash [hx.1]
  have h₁ := ((continuous_power_log n hn).intervalIntegrable 0 1 (μ := volume)).const_mul
    (n+1 : ℝ)
  have h₂ : IntervalIntegrable (fun x ↦ x^n) volume (0:ℝ) 1 :=  (continuous_id'.pow n).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_power_log (n+1) (by omega)).continuousOn hd (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul, integral_pow] at h
  simp at h
  cash

lemma entropy (n : ℕ) : Moment n (fun x ↦ x * log x) (-((n+1)/(n+2))) where
  cont := ((continuous_id'.pow n).mul continuous_mul_log).continuousOn
  val := by
    simp only [RCLike.ofReal_real_eq_id, id_eq, ← mul_assoc, ← pow_succ]
    rw [integral_power_log _ (by omega)]
    push_cast
    cash

lemma poleTerm (n : ℕ) (hn : 0 < n) :
    Moment n (fun x ↦ (1-x)*log x) (-(1/(n+1) + 1/(n+2))) := by
  have hl : Moment n log (-((n+2)/(n+1))) :=
    ⟨(continuous_power_log n hn).continuousOn, by
      simp [integral_power_log n hn]
      cash⟩
  simp only [sub_mul, one_mul]
  exact (hl.sub (entropy n)).reval (by cash)

lemma ramp (n : ℕ) {c : ℝ} (hc : c ∈ I) :
    Moment n (fun x ↦ max (c-x) 0) (c^(n+2)) := by
  have h : Continuous (fun x ↦ x^n * max (c-x) 0) := by fun_prop
  refine ⟨h.continuousOn,?_⟩
  have h0 : (∫ x in c..1, x^n * max (c-x) 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) ?_]
    · simp
    rw [uIcc_of_le hc.2]; exact fun x hx ↦ by simp [hx.1]
  have hi (m : ℕ) : IntervalIntegrable (fun x ↦ x^m) volume 0 c :=
    (continuous_id'.pow m).intervalIntegrable 0 c
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 c) (h.intervalIntegrable c 1), h0, add_zero,
    intervalIntegral.integral_congr (g := fun x ↦ c*x^n - x^(n+1)) ?_,
    intervalIntegral.integral_sub ((hi _).const_mul _) (hi _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · simp
    field_simp
    ring
  · rw [uIcc_of_le hc.1]
    intro x hx
    simp only [max_eq_left (sub_nonneg.mpr hx.2)]
    ring

open Complex in
lemma cpow (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Moment n (fun x ↦ (x:ℂ)^z) (((n:ℂ)+2)*((n:ℂ)+1)/(n+z+1)) := by
  have hn : 0 < ((n:ℂ)+z).re := by simp; cash
  have he (x : ℝ) : (x:ℂ)^n * (x:ℂ)^z = (x:ℂ)^((n:ℂ)+z) := by
    by_cases hx : x = 0
    · simp only [hx, ofReal_zero, zero_cpow (show z ≠ 0 from fun e ↦ by simp [e] at hz),
        zero_cpow (show (n:ℂ)+z ≠ 0 from fun e ↦ by simp [e] at hn), mul_zero]
    rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx), Complex.cpow_natCast]
  have hn' : (n:ℂ)+z+1 ≠ 0 := by intro e; rw [eq_neg_of_add_eq_zero_left e, neg_re, one_re] at hn; cash
  constructor <;> simp only [RCLike.ofReal_eq_complex_ofReal, he]
  · exact (continuous_ofReal_cpow_const hn).continuousOn
  · rw [integral_cpow (.inl (by cash))]
    rw [ofReal_zero, ofReal_one, zero_cpow hn', Complex.one_cpow, sub_zero, ← mul_div_assoc,
      mul_one]

end OAI.NumberTheory.RankCircuits.Zeta.Moments
