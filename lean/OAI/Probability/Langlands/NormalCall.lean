module

public import OAI.Probability.Langlands.Call
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Gaussian call as a function of standard deviation -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OAI.Probability.Langlands

def normalCall (d t : ℝ) : ℝ :=
  callPayoff (gaussianReal 0 (d ^ 2).toNNReal) t

lemma normalCall_integral (d t : ℝ) :
    normalCall d t = ∫ x, max (d*x-t) 0 ∂gaussianReal 0 1 := by
  rw [normalCall, ← callPayoff_map (by fun_prop), gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 2
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg d))

private lemma ltwo (v : ℝ≥0) : MemLp id 2 (gaussianReal 0 v) :=
  memLp_id_gaussianReal' _ (by norm_num)

private lemma hin (d t : ℝ) :
    Integrable (fun x ↦ max (d*x-t) 0) (gaussianReal 0 1) :=
  ((((ltwo 1).integrable (by norm_num)).const_mul d).sub (integrable_const t)).sup
    (integrable_const 0)

lemma normalCall_nonneg (d t : ℝ) : 0 ≤ normalCall d t := callPayoff_nonneg _ _

lemma normalCall_zero (t : ℝ) : normalCall 0 t = max (-t) 0 := by
  simp [normalCall_integral]

lemma normalCall_reflect (d t : ℝ) : normalCall d (-t) = normalCall d t + t := by
  have e := callPayoff_sub_reflect ((ltwo (d^2).toNNReal).integrable (by norm_num)) t
  rw [gaussianReal_map_neg, neg_zero, integral_id_gaussianReal, probReal_univ] at e
  unfold normalCall
  linarith

lemma normalCall_mono {d d' : ℝ} (hd : 0 ≤ d) (h : d ≤ d') (t : ℝ) :
    normalCall d t ≤ normalCall d' t := by
  wlog ht : 0 ≤ t
  · simpa only [normalCall_reflect, add_le_add_iff_right] using this hd h (-t) (by linarith)
  rw [normalCall_integral, normalCall_integral]
  refine integral_mono (hin ..) (hin ..) (fun x ↦ ?_)
  rcases le_total 0 x with hx | hx
  · exact max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_right h hx) _) le_rfl
  rw [max_eq_right (show d*x-t ≤ 0 by nlinarith)]
  exact le_max_right _ _

lemma normalCall_mul {a : ℝ} (ha : 0 ≤ a) (d t : ℝ) :
    normalCall (a*d) (a*t) = a * normalCall d t := by
  rw [normalCall_integral, normalCall_integral, ← integral_const_mul]
  congr 1
  ext x
  rw [mul_max_of_nonneg _ _ ha, mul_zero, mul_assoc, mul_sub]

lemma normalCall_zero_right {d : ℝ} (hd : 0 ≤ d) :
    normalCall d 0 = d * normalCall 1 0 := by
  simpa using normalCall_mul hd 1 0

private lemma absdiff (a b c : ℝ) : |max a c - max b c| ≤ |a-b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    rw [abs_le] <;> constructor <;> simp only [max_eq_right, max_eq_left, ha, hb] <;>
    linarith [le_abs_self (a-b), neg_le_abs (a-b)]

private lemma sqint : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  rw [← variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal]
  simp

lemma abs_normalCall_sub_le (d d' t : ℝ) :
    |normalCall d t - normalCall d' t| ≤ |d-d'| := by
  rw [normalCall_integral, normalCall_integral, ← integral_sub (hin ..) (hin ..)]
  calc
    _ ≤ ∫ x, |d-d'| * ((1+x^2)/2) ∂gaussianReal 0 1 := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le
        ((((integrable_const _).add (ltwo 1).integrable_sq).div_const _).const_mul _)
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs]
      refine (absdiff ..).trans ?_
      rw [sub_sub_sub_cancel_right, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (by
        change |x| ≤ (1+x^2)/2
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (1+x), sq_nonneg (1-x)]) (abs_nonneg _)
    _ = _ := by
      rw [integral_const_mul, integral_div, integral_add (integrable_const _) (show Integrable (fun x : ℝ ↦ x^2) _ from (ltwo 1).integrable_sq), sqint]
      norm_num

lemma continuous_normalCall_left (t : ℝ) : Continuous (fun d ↦ normalCall d t) := by
  apply (lipschitzWith_iff_dist_le_mul.mpr _ : LipschitzWith 1 _).continuous
  intro d d'
  simpa [Real.dist_eq] using abs_normalCall_sub_le d d' t

lemma normalCall_one_zero_pos : 0 < normalCall 1 0 := by
  by_contra! h
  have f : ∀ᵐ x ∂gaussianReal 0 1, x = (0:ℝ) := by
    rw [normalCall_integral] at h
    have hz := (integral_eq_zero_iff_of_nonneg (fun x ↦ le_max_right _ _) (hin ..)).mp
      (le_antisymm h (integral_nonneg (fun x ↦ le_max_right _ _)))
    have hn : ∀ᵐ x ∂gaussianReal 0 1, (0:ℝ) ≤ -x := by
      filter_upwards [hz] with x hx
      exact neg_nonneg.mpr (by simpa using (le_max_left _ _).trans_eq hx)
    have zz := (integral_eq_zero_iff_of_nonneg_ae hn
      ((ltwo 1).integrable (by norm_num)).neg).mp (by rw [integral_neg, integral_id_gaussianReal, neg_zero])
    filter_upwards [zz] with x hx using neg_eq_zero.mp hx
  have : (∫ x, x^2 ∂gaussianReal 0 1) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [f] with x hx using (by simp [hx])
  exact one_ne_zero (sqint.symm.trans this)

end OAI.Probability.Langlands
