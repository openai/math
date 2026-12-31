module

public import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.NumberTheory.Langlands.PNT.Size.Abel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Unweighted natural prime-counting asymptotic by partial summation. -/

namespace OAI.NumberTheory.Langlands.PNT.HasPrimeLaw

open Real Set Filter MeasureTheory
open scoped Topology

private lemma int_bound :
    ∃ C : ℝ, ∀ T : ℝ, 4 ≤ T →
      (∫ t in log 2..T, exp t / t^2) ≤ C + 2 * (exp T / T^2) := by
  let f (t : ℝ) := exp t / t^2
  let g (t : ℝ) := 2 * (exp t / t^2) * (1 - 2/t)
  let G (t : ℝ) := 2 * (exp t / t^2)
  have hf {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (continuous_exp.continuousOn.div
      (continuousOn_id.pow _) (fun _ hx => pow_ne_zero _ (ha.trans_le hx.1).ne'))
  refine ⟨∫ t in log 2..4, f t, fun T hT => ?_⟩
  have ht : log 2 ≤ 4 := by
    rw [log_le_iff_le_exp (by norm_num)]
    linarith only [add_one_le_exp 4]
  have hz {t} (ht : t ∈ Icc (4:ℝ) T) : t ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) ht.1).ne'
  have hg : IntervalIntegrable g volume 4 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    unfold g
    fun_prop (disch := aesop)
  have hd : ∀ t ∈ uIcc (4:ℝ) T, HasDerivAt G (g t) t := by
    rw [uIcc_of_le hT]
    intro t ht
    have ht0 := hz ht
    convert! (((hasDerivAt_exp t).div ((hasDerivAt_id' t).pow 2)
      (pow_ne_zero _ ht0)).const_mul 2) using 1
    unfold g
    simp only [Pi.pow_apply]
    field_simp
    ring
  change (∫ t in log 2..T, f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf (log_pos (by norm_num)) ht) (hf (by norm_num) hT)]
  gcongr
  calc
    _ ≤ ∫ t in (4:ℝ)..T, g t := by
      apply intervalIntegral.integral_mono_on hT (hf (by norm_num) hT) hg
      intro t ht
      unfold f g
      have ha : 2/t ≤ 1/2 := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<4) ht.1)]
        linarith only [ht.1]
      have hq : 0 ≤ exp t / t^2 := by positivity
      nlinarith only [mul_nonneg hq (sub_nonneg.mpr ha)]
    _ = G T - G 4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg
    _ ≤ G T := sub_le_self _ (by unfold G; positivity)

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Size ι} {w : ι → E} {d : E} {r : Rate}

private lemma total_bound_simple (h : HasPrimeLaw r S w d) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ‖S.total w (Iio t)‖ ≤ C * exp t := by
  obtain ⟨c, hc, K, hK, he⟩ := h.theta_exp_bound
  refine ⟨K * 64 + ‖d‖, by positivity, fun t ht => ?_⟩
  have he' := S.norm_total_cut
    ((continuous_const.mul continuous_exp).mul (r.continuous c)) he ht
    (show Cut t (Iio t) from ⟨.rfl, Iio_subset_Iic_self⟩)
  calc
    _ ≤ ‖S.total w (Iio t) - exp t • d‖ + ‖exp t • d‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), add_mul, mul_comm ‖d‖,
        mul_right_comm K]
      exact add_le_add_left (he'.trans (mul_le_mul_of_nonneg_left (r.bounded hc ht)
        (mul_nonneg hK.le (exp_pos t).le))) _

variable [CompleteSpace E]

private lemma count_diff (h : HasPrimeLaw r S w d) :
    ∃ C K : ℝ, ∀ T : ℝ, 4 ≤ T →
      ‖(∑ i ∈ S.through (exp T), w i) - T⁻¹ • S.theta w (exp T)‖ ≤
        C * (K + 2 * (exp T / T^2)) := by
  obtain ⟨K, hK⟩ := int_bound
  obtain ⟨C, hC, he⟩ := h.total_bound_simple
  refine ⟨C, K, fun T hT => ?_⟩
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hlT : log 2 ≤ T := by
    rw [log_le_iff_le_exp (by norm_num)]
    linarith only [add_one_le_exp T, hT]
  have hz : ∀ x ∈ Icc (log 2) T, x ≠ 0 := fun _ hx => (hl.trans_le hx.1).ne'
  have hq : ∀ i, log 2 ≤ S.L i := fun i =>
    log_le_log (by norm_num) (by exact_mod_cast S.two_le i)
  have hcont : ContinuousOn (fun t : ℝ => -(t^2)⁻¹) (Icc (log 2) T) := by
    fun_prop (disch := aesop)
  have hab := S.abel w hlT hq (Cut.closed T) hcont (fun t => t⁻¹)
    (fun t ht => hasDerivAt_inv (hz t ht))
  simp only [smul_smul, inv_mul_cancel₀ (S.L_pos _).ne', one_smul, S.window_Iic,
    S.total_Iic, neg_smul, intervalIntegral.integral_neg, sub_neg_eq_add] at hab
  rw [hab, add_sub_cancel_left]
  calc
    _ ≤ ∫ t in log 2..T, C * (exp t / t^2) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hlT
      · refine Eventually.of_forall ?_
        intro t ht
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹)]
        exact (mul_le_mul_of_nonneg_left (he t (hl.trans ht.1).le) (by positivity)).trans
          (le_of_eq (by ring))
      · apply ContinuousOn.intervalIntegrable_of_Icc hlT
        fun_prop (disch := aesop)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hK T hT) hC.le

public theorem count_limit (h : HasPrimeLaw r S w d) :
    Tendsto (fun X => (log X / X) • (∑ i ∈ S.through X, w i)) atTop (𝓝 d) := by
  obtain ⟨C, K, he⟩ := h.count_diff
  have he' : Tendsto (fun X =>
      (log X / X) • (∑ i ∈ S.through X, w i) - X⁻¹ • S.theta w X) atTop (𝓝 0) := by
    have hD : Tendsto (fun T => C * (K * (T * exp (-T)) + 2 * T⁻¹)) atTop (𝓝 0) := by
      simpa using (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul K).add
        (tendsto_inv_atTop_zero (𝕜 := ℝ) |>.const_mul 2)).const_mul C
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hD.comp tendsto_log_atTop) (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0,
      tendsto_log_atTop.eventually (eventually_ge_atTop 4)] with X hx h4
    have ht : 0 < log X := (by norm_num : (0:ℝ)<4).trans_le h4
    have hh := he (log X) h4
    rw [exp_log hx] at hh
    rw [show X⁻¹ = log X / X * (log X)⁻¹ by field_simp,
      ← smul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht hx)]
    refine (mul_le_mul_of_nonneg_left hh (div_pos ht hx).le).trans (le_of_eq ?_)
    simp only [Function.comp_apply, exp_neg, exp_log hx]
    field_simp
  simpa using he'.add h.theta_limit

end OAI.NumberTheory.Langlands.PNT.HasPrimeLaw
