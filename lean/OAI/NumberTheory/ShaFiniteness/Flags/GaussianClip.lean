module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A crude clipping-error estimate

Control tails in `d₂` by a coarse eighth-moment estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

variable {X : Type u} [Flags X] [FlagTheory.{u}]

lemma dist_sq_clip (x : X) (a b : ℝ) : dist x (clip x a b) ^ 2 =
    ∫ t, (max (min t b) a - t) ^ 2 ∂displ 0 x := by
  obtain ⟨S, h, hx, hy⟩ := exists_maxFlat_pair x (clip x a b)
  obtain ⟨μ, k⟩ := h.scores
  have ex : μ.map (fun ω ↦ ω x) = displ 0 x := by simpa using k.map_eval hx
  have ey : μ.map (fun ω ↦ ω (clip x a b) - ω x) = displ x (clip x a b) := by
    simpa using k.map_diff hx hy
  rw [← displ_second (bt_tight _) (bt_tight _), ← ey, ← ex,
    integral_map (by fun_prop) (by fun_prop),
    integral_map (measurable_pi_apply x).aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  have hb := h.anchor_mem b
  filter_upwards [k.ae_inf hx hb, k.ae_sup (h.inf_mem hx hb) (h.anchor_mem a),
    k.ae_anchor a, k.ae_anchor b] with ω h₁ h₂ h₃ h₄
  rw [clip, h₂, h₁, h₃, h₄]

omit [FlagTheory.{u}] in
private lemma clip_point {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (max (min t a) (-a) - t) ^ 2 ≤ t ^ 8 / a ^ 6 := by
  rcases le_total t (-a) with ht|ht
  · rw [max_eq_right (le_trans (min_le_left ..) ht)]
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (-t)^2 * (-t)^6 := by gcongr <;> linarith
      _ = _ := by ring
  rw [max_eq_left (le_min ht (by linarith))]
  rcases le_total t a with h|h
  · rw [min_eq_left h, sub_self]
    norm_num
    positivity
  · rw [min_eq_right h, show (a-t)^2 = (t-a)^2 by ring, le_div_iff₀ (by positivity)]
    calc
      _ ≤ t^2 * t^6 := by gcongr; linarith
      _ = _ := by ring

omit [FlagTheory.{u}] in
private lemma tail_point (x : ℝ) :
    x ^ 8 ≤ 40320 * (Real.exp x + Real.exp (-x)) := by
  have h (x : ℝ) (hx : 0 ≤ x) : x ^ 8 ≤ 40320 * Real.exp x := by
    have h := Real.pow_div_factorial_le_exp x hx 8
    norm_num [Nat.factorial] at h
    linarith
  rcases le_total 0 x with hx|hx
  · linarith [h x hx, Real.exp_pos (-x)]
  · linarith [h (-x) (by linarith), Real.exp_pos x]

omit [FlagTheory.{u}] in
private lemma clip_bound (v : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    ∫ t, (max (min t a) (-a) - t)^2 ∂gaussianReal 0 v ≤
      1e6 * (v : ℝ)^4 / a^6 := by
  rcases eq_or_ne v 0 with rfl|hv
  · simp [min_eq_left ha.le, max_eq_left (neg_nonpos.mpr ha.le)]
  have hv' : 0 < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  let r := (Real.sqrt v)⁻¹
  have hr : (v : ℝ) * r^2 = 1 := by rw [inv_pow, Real.sq_sqrt hv'.le, mul_inv_cancel₀ hv'.ne']
  have hm (x : ℝ) : (∫ t, Real.exp (x*t) ∂gaussianReal 0 v) =
      Real.exp (0*x + v*x^2/2) := congrFun mgf_fun_id_gaussianReal x
  refine le_trans (b := ∫ t, (v : ℝ)^4 *
      (40320 * (Real.exp (r*t) + Real.exp (-r*t))) / a^6 ∂gaussianReal 0 v) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · exact ((((integrable_exp_mul_gaussianReal r).add
        (integrable_exp_mul_gaussianReal (-r))).const_mul _).const_mul _).div_const _
    · exact .of_forall fun t ↦ (clip_point ha t).trans
        (div_le_div_of_nonneg_right (by
          rw [neg_mul]
          refine le_trans (b := (v : ℝ)^4 * (r*t)^8) ?_
            (mul_le_mul_of_nonneg_left (tail_point _) (by positivity))
          rw [mul_pow, ← mul_assoc, show 8 = 2*4 from rfl, pow_mul r, ← mul_pow,
            hr, one_pow, one_mul]) (by positivity))
  · rw [integral_div, integral_const_mul, integral_const_mul,
      integral_add (integrable_exp_mul_gaussianReal r) (integrable_exp_mul_gaussianReal (-r)),
      hm, hm, neg_sq, hr, zero_mul, zero_mul, zero_add]
    have h : Real.exp (1/2) ≤ 2 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      simpa [show (1 : ℝ)-2⁻¹ = 1/2 by norm_num] using
        Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    rw [mul_comm (1e6:ℝ)]
    gcongr
    linarith

lemma gaussian_clip {x : X} {a : ℝ} {v : ℝ≥0}
    (h : displ 0 x = gaussianReal 0 v) (ha : 0 < a) :
    dist x (clip x (-a) a) ^ 2 ≤ 1e6 * (v : ℝ)^4 / a^6 := by
  rw [dist_sq_clip, h]
  exact clip_bound _ ha


lemma gaussian_clip_weighted {x : X} {a c : ℝ} {v : ℝ≥0}
    (h : displ 0 x = ENNReal.ofReal c • gaussianReal 0 v)
    (hc : 0 ≤ c) (ha : 0 < a) :
    dist x (clip x (-a) a) ^ 2 ≤ c * (1e6 * (v : ℝ)^4 / a^6) := by
  rw [dist_sq_clip, h, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (clip_bound _ ha) hc

end OAI.NumberTheory.ShaFiniteness
