module

public import OAI.NumberTheory.RankCircuits.Analytic.Gauge
public import OAI.NumberTheory.RankCircuits.Config.Cost
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real Set MeasureTheory Filter

def avg (f : ℝ → ℝ) :=
  ∫ x in Ioi (0 : ℝ), exp (-x) * f x

lemma avg_log :
    avg (fun x ↦ x * log x) = 1 - eulerMascheroniConstant := by
  have hg : Complex.Gamma =ᶠ[nhds ((1:ℕ)+1 : ℂ)] Complex.GammaIntegral := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds
      (show 0 < ((1:ℕ)+1 : ℂ).re by norm_num))] using fun _ ↦ Complex.Gamma_eq_integral
  have h := hg.deriv_eq
  rw [Complex.deriv_Gamma_nat, (Complex.hasDerivAt_GammaIntegral
    (show 0 < ((1:ℕ)+1 : ℂ).re by norm_num)).deriv] at h
  norm_num at h
  rw [← Complex.ofReal_inj, avg, Complex.ofReal_sub, Complex.ofReal_one,
    ← integral_complex_ofReal]
  rw [sub_eq_neg_add, h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  push_cast
  ring

structure Mean (f : ℝ → ℝ) (r : ℝ) : Prop where
  int : IntegrableOn (fun x ↦ exp (-x) * f x) (Ioi 0)
  eq : avg f = r

variable {f g : ℝ → ℝ} {r s : ℝ}

lemma Mean.of_ne_zero (h : avg f = r) (hne : r ≠ 0) : Mean f r :=
  ⟨by by_contra hh; exact hne (h.symm.trans (integral_undef hh)),h⟩

lemma Mean.add (hf : Mean f r) (hg : Mean g s) :
    Mean (fun x ↦ f x + g x) (r+s) := by
  constructor
  · simp_rw [mul_add]
    exact hf.int.add hg.int
  rw [← hf.eq, ← hg.eq, avg, avg, avg, ← integral_add hf.int hg.int]
  simp_rw [mul_add]

lemma Mean.mul (c : ℝ) (hf : Mean f r) :
    Mean (fun x ↦ c * f x) (c*r) := by
  constructor
  · simp_rw [mul_left_comm (exp _) c]
    exact hf.int.const_mul c
  rw [← hf.eq, avg, avg, ← integral_const_mul]
  simp_rw [mul_left_comm (exp _) c]

lemma mean_pow (n : ℕ) : Mean (fun x ↦ x^n) n.factorial := by
  refine Mean.of_ne_zero ?_ (by positivity)
  rw [avg, ← Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity), add_sub_cancel_right]
  simp_rw [Real.rpow_natCast]

lemma mean_const (c : ℝ) : Mean (fun _ ↦ c) c := by
  simpa using (mean_pow 0).mul c

lemma mean_id : Mean (fun x ↦ x) 1 := by simpa using mean_pow 1

lemma mean_sq : Mean (fun x ↦ x^2) 2 := by simpa using mean_pow 2

lemma mean_moment (a b c d : ℝ) :
    Mean (fun x ↦ a + b*x + c*x^2 + d*(x*log x))
      (a + b + c*2 + d*(1 - eulerMascheroniConstant)) := by
  simpa only [mul_one] using ((((mean_const a).add (mean_id.mul b)).add (mean_sq.mul c)).add
    ((Mean.of_ne_zero avg_log (by cash [eulerMascheroniConstant_lt_two_thirds])).mul d))

lemma mean_gauge {a : ℝ} (ha : 0 < a) (hf : Config.Gauge f) :
    Mean (fun x ↦ f (a⁻¹ * x)) (Config.expAvg a f) := by
  constructor
  · obtain ⟨hc,C,hC⟩ := hf
    have hm := ((mean_const 1).add (mean_id.mul a⁻¹)).mul C
    refine Integrable.mono' hm.int (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    · exact (by fun_prop : ContinuousOn (fun x ↦ exp (-x)) _).mul
        (hc.comp' (by fun_prop) (fun x hx ↦ show 0 ≤ a⁻¹ * x by cash [mem_Ioi.mp hx]))
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    gcongr
    exact hC _ (by cash [mem_Ioi.mp hx])
  · have h := integral_comp_mul_left_Ioi (fun x ↦ exp (-x) * f (a⁻¹ * x)) 0 ha
    simp_rw [mul_zero, smul_eq_mul, inv_mul_cancel_left₀ ha.ne'] at h
    rw [eq_inv_mul_iff_mul_eq₀ ha.ne'] at h
    rw [avg, ← h, ← integral_const_mul, Config.expAvg]
    simp_rw [neg_mul, mul_assoc]

lemma Mean.le (hf : Mean f r) (hg : Mean g s) (h : ∀ x, 0 < x → f x ≤ g x) : r ≤ s := by
  rw [← hf.eq, ← hg.eq]
  exact setIntegral_mono_on hf.int hg.int measurableSet_Ioi fun x hx ↦
    mul_le_mul_of_nonneg_left (h x hx) (exp_pos _).le

lemma gauge_lipschitzWith {K} (hf : LipschitzWith K f) : Config.Gauge f := by
  refine ⟨hf.continuous.continuousOn, |f 0|+K, fun x hx ↦ ?_⟩
  cash [hf.dist_le_mul x 0, K.coe_nonneg]

end OAI.NumberTheory.RankCircuits.GScan
