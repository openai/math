module

public import OAI.NumberTheory.Langlands.FourierUnit
public import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral

/-!
# Unit-window bounds and power decay
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter Set MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands

variable {μ ν : Measure ℝ} {w v : ℝ → ℝ}

lemma one_add_abs_add_le (x y : ℝ) : 1 + |x+y| ≤ (1 + |x|) * (1 + |y|) := by
  nlinarith [abs_add_le x y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

lemma neg_rpow_local {p : ℝ} (hp : 0 ≤ p) (a : ℝ) {t x : ℝ} (h : |t-x| ≤ 1) :
    (1+|x-a|)^(-p) ≤ (2:ℝ)^p * (1+|t-a|)^(-p) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hp
  rw [show t-a = (t-x) + (x-a) by ring]
  exact (one_add_abs_add_le ..).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

variable {p q : ℝ}

/-- Uniform integral bound, with constant independent of the measure and center. -/
lemma integral_bound_neg_rpow (hq : 0 ≤ q) (hp : q + 1 < p) :
    ∃ K, 0 ≤ K ∧ ∀ (μ : Measure ℝ) (a C : ℝ), 0 ≤ C →
      (∀ t, μ (Icc (t-1) (t+1)) ≤ ENNReal.ofReal (C * (1+|t-a|)^q)) →
      Integrable (fun t ↦ (1+|t-a|)^(-p)) μ ∧
      ∫ t, (1+|t-a|)^(-p) ∂μ ≤ K*C := by
  let k := fun t : ℝ ↦ (1+|t|)^(-(p-q))
  have hi : Integrable k := integrable_one_add_norm (by simp; linarith)
  refine ⟨2^p * ∫ t, k t, mul_nonneg (by positivity) (integral_nonneg (by intro; unfold k; positivity)),
    fun μ a C hC h ↦ ?_⟩
  let g := fun t ↦ 2^p * (1+|t-a|)^(-p)
  have he (t) : g t * (C*(1+|t-a|)^q) = (2^p*C) * k (t-a) := by
    unfold g k
    rw [show -(p-q) = -p+q by ring, Real.rpow_add (by positivity)]
    ring
  have hc : Continuous fun t ↦ (1+|t-a|)^(-p) := by
    exact Continuous.rpow_const (by fun_prop) fun _ ↦ .inl (by positivity)
  have hb := unit_bound_integral_of_local (fun _ ↦ mul_nonneg hC (by positivity)) h
    hc.aestronglyMeasurable (show Continuous g from continuous_const.mul hc)
    (fun _ ↦ by unfold g; positivity)
    (by simp only [he]; exact (hi.comp_sub_right a).const_mul _)
    (Eventually.of_forall fun _ _ ht ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact neg_rpow_local (by linarith) a ht)
  refine ⟨hb.1, (integral_mono_ae hb.1 hb.1.norm (Eventually.of_forall fun _ ↦ le_abs_self _)).trans
    (hb.2.trans ?_)⟩
  simp only [he, integral_const_mul, integral_sub_right_eq_self]
  exact le_of_eq (by ring)

lemma log_two_add_abs_pos (t : ℝ) : 0 < Real.log (2+|t|) :=
  Real.log_pos (by linarith [abs_nonneg t])

/-- Log-weight is moderate with any positive exponent. -/
lemma log_weight_moderate (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ t a : ℝ,
      A + Real.log (2+|t|) ≤ C * (A + Real.log (2+|a|)) * (1+|t-a|)^q := by
  let D := (Real.log 2 * q)⁻¹
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨1+D, by simpa, fun A hA t a ↦ ?_⟩
  have hpa := log_two_add_abs_pos a
  have ht : Real.log (2+|t|) ≤ Real.log (2+|a|) + Real.log (1+|t-a|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have := abs_add_le (t-a) a
    rw [sub_add_cancel] at this
    nlinarith [abs_nonneg a, abs_nonneg (t-a)]
  have hDa : q⁻¹ ≤ D * (A + Real.log (2+|a|)) := by
    have ha : Real.log 2 ≤ Real.log (2+|a|) := Real.log_le_log (by norm_num) (by simp)
    calc
      _ = D * Real.log 2 := by unfold D; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hD
  rw [add_mul, add_mul, one_mul]
  refine (show _ ≤ A + Real.log (2+|a|) + Real.log (1+|t-a|) by linarith).trans (add_le_add ?_ ?_)
  · exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by simp) hq.le)
  · refine (Real.log_le_rpow_div (by positivity) hq).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hDa (by positivity)

/-- Uniform estimate against logarithmic-growth measures. -/
lemma integral_bound_neg_rpow_log (hp : 1 < p) :
    ∃ K, 0 ≤ K ∧ ∀ (μ : Measure ℝ) (A C : ℝ), 0 ≤ A → 0 ≤ C →
      (∀ t, μ (Icc (t-1) (t+1)) ≤ ENNReal.ofReal (C * (A + Real.log (2+|t|)))) →
      ∀ a, Integrable (fun t ↦ (1+|t-a|)^(-p)) μ ∧
      ∫ t, (1+|t-a|)^(-p) ∂μ ≤ K * C * (A + Real.log (2+|a|)) := by
  obtain ⟨q, hq, hq'⟩ := exists_between (show 0 < p-1 by linarith)
  obtain ⟨K, hK, h⟩ := integral_bound_neg_rpow hq.le (show q+1 < p by linarith)
  obtain ⟨D, hD, hD'⟩ := log_weight_moderate hq
  have hD0 := zero_le_one.trans hD
  refine ⟨K*D, by positivity, fun μ A C hA hC hμ a ↦ ?_⟩
  rw [show K*D*C*(A+_) = K * (C * (D * (A + Real.log (2+|a|)))) by ring]
  have := log_two_add_abs_pos a
  refine h μ a _ (by positivity) (fun t ↦ (hμ t).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD' A hA t a) hC

lemma HasUnitBound.integrable_neg_rpow (h : HasUnitBound μ (fun t ↦ (1+|t|)^q))
    (hq : 0 ≤ q) (hp : q+1 < p) :
    Integrable (fun t ↦ (1+|t|)^(-p)) μ := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨_, _, hi⟩ := integral_bound_neg_rpow hq hp
  simpa using (hi μ 0 C hC (by simpa)).1

lemma HasUnitBound.integrable_neg_rpow_log
    (h : HasUnitBound μ (fun t ↦ Real.log (2+|t|))) (hp : 1 < p) :
    Integrable (fun t ↦ (1+|t|)^(-p)) μ := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨_, _, hi⟩ := integral_bound_neg_rpow_log hp
  simpa using (hi μ 0 C le_rfl hC (by simpa) 0).1

lemma HasUnitBound.hasTemperateGrowth {n : ℕ}
    (h : HasUnitBound μ (fun t ↦ (1+|t|)^n)) :
    μ.HasTemperateGrowth := by
  have h' : HasUnitBound μ (fun t ↦ (1+|t|)^(n:ℝ)) := by simpa
  exact ⟨n+2, h'.integrable_neg_rpow (by positivity) (by push_cast; linarith)⟩

lemma HasUnitBound.hasTemperateGrowth_log
    (h : HasUnitBound μ (fun t ↦ Real.log (2+|t|))) :
    μ.HasTemperateGrowth :=
  ⟨2, h.integrable_neg_rpow_log (by norm_num)⟩

lemma integrable_of_power_decay {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {C : ℝ}
    {n : ℕ} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun t ↦ (1+|t|)^(-(n:ℝ))) μ)
    (hd : ∀ t, (1+|t|)^n * ‖f t‖ ≤ C) :
    Integrable f μ := by
  refine (hi.const_mul C).mono' hf (Eventually.of_forall fun t ↦ ?_)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  exact hd t

lemma hasTemperateGrowth_iff_unit :
    μ.HasTemperateGrowth ↔ ∃ n : ℕ, HasUnitBound μ (fun t ↦ (1+|t|)^n) := by
  refine ⟨?_, fun ⟨_, h⟩ ↦ h.hasTemperateGrowth⟩
  rintro ⟨n, hn⟩
  let k := fun t : ℝ ↦ (1+|t|)^(-(n:ℝ))
  have hk (t) : 0 ≤ k t := Real.rpow_nonneg (by positivity) _
  have hi : Integrable k μ := hn
  refine ⟨n, (∫ t, k t ∂μ) * 2^n, mul_nonneg (integral_nonneg hk) (by positivity), fun t ↦ ?_⟩
  rw [mul_assoc, ← integral_mul_const,
    ofReal_integral_eq_lintegral_ofReal (hi.mul_const _)
      (Eventually.of_forall fun x ↦ mul_nonneg (hk x) (by positivity))]
  rw [← lintegral_indicator_one measurableSet_Icc]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ Icc (t-1) (t+1)
  · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    unfold k
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_inv_mul_iff₀ (by positivity),
      mul_one, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    obtain ⟨_, _⟩ := hx
    rw [← sub_add_cancel x t]
    exact (one_add_abs_add_le ..).trans (mul_le_mul_of_nonneg_right
      (by rw [← le_sub_iff_add_le', abs_le]; constructor <;> linarith) (by positivity))
  · rw [indicator_of_notMem hx]; exact zero_le

end OAI.NumberTheory.Langlands
