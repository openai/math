module

public import OAI.NumberTheory.Langlands.PNT.EulerEst.HatPrimes
public import OAI.NumberTheory.Langlands.EulerData.Trace

/-!
Weil formula test function for the trapezoid, and the local side.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.EulerEst

open Analysis.Langlands
open Set MeasureTheory Complex
open scoped ComplexConjugate
variable {K : Type} [Field K] [NumberField K]
  (D : EulerData K) (H : Hat) (τ : ℝ)

def test (x : ℝ) : ℂ :=
  exp ((1/2 + I * τ) * x) * H.f x

lemma test_cont : Continuous (test H τ) := by unfold test; fun_prop

lemma test_mem {x : ℝ} (hx : test H τ x ≠ 0) : x ∈ Ioo (1/4) H.t :=
  H.mem fun h => hx (by simp [test,h])

lemma test_zero {x : ℝ} (hx : x ≤ 0) : test H τ x = 0 :=
  by_contra fun ne => by linarith [(test_mem H τ ne).1]

lemma test_support : HasCompactSupport (test H τ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ hx => Ioo_subset_Icc_self (test_mem H τ hx))

lemma test_lip : ∃ C > 0, ∀ x : ℝ, ‖test H τ x - test H τ 0‖ ≤ C * |x| := by
  refine ⟨4 * Real.exp (H.t/2), by positivity, fun x => ?_⟩
  rw [test_zero H τ le_rfl, sub_zero]
  by_cases hx : test H τ x = 0
  · rw [hx, norm_zero]; positivity
  obtain ⟨a,b⟩ := test_mem H τ hx
  rw [test, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (H.nonneg _), abs_of_pos
    (by linarith), mul_comm 4, mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (by simp; linarith)) (by linarith [H.le_one x])
    (H.nonneg x) (by positivity)

lemma test_transform (z : ℂ) : laplace (test H τ) (z - 1/2) = H.L (z + I * τ) := by
  rw [laplace, Hat.L, laplace]
  apply integral_congr_ae; filter_upwards with x
  change exp _ * test H τ x = exp _ * (H.f x : ℂ)
  rw [test, ← mul_assoc, ← exp_add, ← add_mul, ← add_assoc, sub_add_cancel]

lemma test_decay (σ : ℝ) :
    ∃ C > 0, ∀ t : ℝ, ‖laplace (test H τ) (σ + I * t)‖ ≤ C / (1 + t^2) := by
  let β := max (σ + 1/2) 0
  have t_pos := H.t_pos
  have d := sub_pos.mpr H.lt
  refine ⟨Real.exp (β*H.t) * H.t * (1 + 2*τ^2) +
      2*(2 * Real.exp (β*H.t) * (H.t-H.s)⁻¹ + 8 * Real.exp (β * (1/2))),
      by positivity, fun t => ?_⟩
  rw [← add_sub_cancel_right ((σ : ℂ) + I*t) (1/2), test_transform,
    le_div_iff₀ (by positivity)]
  set z := (σ : ℂ) + I*t + 1/2 + I*τ
  have hβ : 0 ≤ β := le_max_right ..
  have hz : z.re ≤ β := by simp [z,β]
  have ht : t^2 ≤ 2 * τ^2 + 2 * ‖z‖^2 := by
    have h := sq_le_sq' (show -‖z‖ ≤ z.im from neg_le_of_abs_le (abs_im_le_norm z)) (im_le_norm z)
    rw [show z.im = t + τ by simp [z]] at h
    linarith [sq_nonneg (t+2*τ)]
  linarith [H.L_sq hβ hz, mul_le_mul_of_nonneg_left ht (norm_nonneg (H.L z)),
    mul_le_mul_of_nonneg_right (H.L_le hβ hz) (show 0 ≤ 1 + 2*τ^2 by positivity)]

lemma primeTerm_eq (p : FinPlace K × ℕ+) :
    D.primeTerm (test H τ) p = H.f (primeTimeK p) • term D τ p := by
  rw [EulerData.primeTerm, test, primeWeightK, ofReal_mul, ofReal_exp, term, real_smul]
  push_cast
  set x := (primeTimeK p : ℂ)
  rw [show I * τ * x = -x/2 + (1/2 + I*τ)*x by ring, exp_add]
  ring

private lemma half_zero {h : ℝ → ℂ} (hh : ∀ x, 0 ≤ x → h x = 0) : D.half h = 0 := by
  have hp (p : FinPlace K × ℕ+) : D.primeTerm h p = 0 := by
    have ht : 0 < primeTimeK p := L_pow p ▸ (powers K).L_pos p
    rw [EulerData.primeTerm, hh _ ht.le, mul_zero]
  have ha (μ : ℂ) : archDist μ h = 0 := by
    rw [archDist, hh _ le_rfl, mul_zero, zero_add]
    refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) ?_).trans (by simp)
    intro x hx
    simp [archIntegrand, hh _ le_rfl, hh x (le_of_lt hx)]
  simp [EulerData.half, hp, ha, hh 0 le_rfl]

private lemma arch_integrand {μ : ℂ} (hμ : 0 ≤ μ.re) (x : ℝ) :
    ‖archIntegrand μ (test H τ) x‖ ≤ 3 := by
  rw [archIntegrand, test_zero H τ le_rfl, mul_zero, sub_zero]
  by_cases hx : test H τ x = 0
  · simp [hx]
  have a := (test_mem H τ hx).1
  have d : 1/3 ≤ ‖1 - exp (-2*x)‖ := by
    have hl : ‖exp (-2*x)‖ ≤ 2/3 := by
      rw [norm_exp, neg_mul, neg_re, Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
      refine le_trans ?_ (Real.add_one_le_exp _)
      simp; linarith
    exact le_trans (by rw [norm_one]; linarith) (norm_sub_norm_le _ _)
  rw [test, ← mul_assoc, ← exp_add, ← add_mul, norm_div, norm_mul, norm_exp, norm_real,
    Real.norm_of_nonneg (H.nonneg _), div_le_iff₀ (by linarith)]
  refine le_trans ((mul_le_of_le_one_left (H.nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (H.le_one _)) (by linarith)
  rw [mul_re, ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by simp; linarith)
    (by rw [ofReal_re]; linarith)

private lemma arch_le {μ : ℂ} (hμ : 0 ≤ μ.re) :
    ‖archDist μ (test H τ)‖ ≤ 3 * H.t := by
  rw [archDist, test_zero H τ le_rfl, mul_zero, zero_add]
  have hc : ∀ x ∉ Ioc 0 H.t, archIntegrand μ (test H τ) x = 0 := by
    intro x hx
    have he : test H τ x = 0 := by
      by_contra ne; obtain ⟨a,b⟩ := test_mem H τ ne; exact hx ⟨by linarith, b.le⟩
    simp [archIntegrand, he, test_zero H τ le_rfl]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      (fun x hx => hc x (fun h => hx h.1)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hc,
    ← intervalIntegral.integral_of_le H.t_pos.le]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x _ => arch_integrand H τ hμ x)).trans_eq (by rw [sub_zero, abs_of_pos H.t_pos])

lemma trace_le (hD : D.Tempered) :
    ‖D.trace (test H τ) - smooth D H τ‖ ≤ D.shifts.card * (3 * H.t) := by
  have hh : D.half (fun x => conj (test H τ (-x))) = 0 :=
    half_zero D (fun x hx => by rw [test_zero H τ (neg_nonpos.mpr hx), map_zero])
  rw [EulerData.trace, hh, map_zero, add_zero, EulerData.half, test_zero H τ le_rfl, mul_zero,
    sub_zero, tsum_congr (primeTerm_eq D H τ), smooth, add_sub_cancel_left]
  exact map_norm_le (fun μ h => arch_le H τ (hD.shifts_nonneg μ h))

end OAI.NumberTheory.Langlands.PNT.EulerEst
