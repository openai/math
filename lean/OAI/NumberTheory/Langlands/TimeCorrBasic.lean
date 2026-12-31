module

public import OAI.Analysis.Langlands.TimeCorr
public import OAI.NumberTheory.Langlands.CorrInput
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open MeasureTheory
open scoped ComplexConjugate

variable {f g : ℝ → ℂ}

/-- Hermitian symmetry. -/
lemma timeCorr_neg (f g : ℝ → ℂ) (t : ℝ) :
    timeCorr f g (-t) = conj (timeCorr g f t) := by
  rw [timeCorr, timeCorr, ← integral_conj, ← integral_add_right_eq_self _ t]
  simp [mul_comm]

lemma timeCorr_zero (f : ℝ → ℂ) :
    timeCorr f f 0 = ↑(∫ x, ‖f x‖ ^ 2) := by
  rw [timeCorr, ← integral_complex_ofReal]
  simp [Complex.conj_mul']

lemma timeCorr_support {t} (h : timeCorr f g t ≠ 0) :
    ∃ x, f x ≠ 0 ∧ g (x+t) ≠ 0 := by
  by_contra! hn
  have hz (x) : conj (f x) * g (x+t) = 0 := by
    by_cases hx : f x = 0
    · simp [hx]
    · rw [hn x hx, mul_zero]
  exact h (by simp [timeCorr, hz])

lemma timeCorr_hasCompactSupport (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (timeCorr f g) := by
  rw [compactSupport_radius] at *
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨B+A, add_pos hB hA, fun t ht => ?_⟩
  obtain ⟨x, hx, hx'⟩ := timeCorr_support ht
  calc
    _ = |x+t-x| := by simp
    _ ≤ |x+t| + |x| := abs_sub ..
    _ ≤ _ := add_le_add (hg _ hx') (hf _ hx)

lemma corr_integrable_of_bound (hf : AEStronglyMeasurable f) {B : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ B) (hg : Integrable g) (t : ℝ) :
    Integrable (fun x => conj (f x) * g (x+t)) := by
  have hg' := hg.comp_add_right t
  apply (hg'.norm.const_mul B).mono'
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable hf).mul hg'.aestronglyMeasurable
  · refine .of_forall fun x => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

lemma IsCorrInput.corr_integrable (hf : IsCorrInput f) (hg : IsCorrInput g) (t : ℝ) :
    Integrable (fun x => conj (f x) * g (x+t)) := by
  obtain ⟨_, _, hb⟩ := hf.bounded
  exact corr_integrable_of_bound hf.aestronglyMeasurable hb hg.integrable t

lemma norm_timeCorr_sub_le (hf : AEStronglyMeasurable f) {B : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ B) (hg : Integrable g) (u v : ℝ) :
    ‖timeCorr f g u - timeCorr f g v‖ ≤ B * ∫ x, ‖g (x+(u-v)) - g x‖ := by
  rw [timeCorr, timeCorr, ← integral_sub (corr_integrable_of_bound hf hb hg _)
    (corr_integrable_of_bound hf hb hg _), ← integral_shift_pair g u v,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le
    (((hg.comp_add_right _).sub (hg.comp_add_right _)).norm.const_mul _)
  refine .of_forall fun x => ?_
  rw [← mul_sub, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

theorem IsCorrInput.lip_timeCorr (hf : IsCorrInput f) (hg : IsCorrInput g) :
    ∃ C > 0, ∀ u v, ‖timeCorr f g u - timeCorr f g v‖ ≤ C * |u-v| := by
  obtain ⟨B, hB, hb⟩ := hf.bounded
  obtain ⟨A, hA, ha⟩ := hg.shift
  refine ⟨B*A, mul_pos hB hA, fun u v => ?_⟩
  rw [mul_assoc]
  exact (norm_timeCorr_sub_le hf.aestronglyMeasurable hb hg.integrable u v).trans
    (mul_le_mul_of_nonneg_left (ha _) hB.le)

theorem IsCorrInput.continuous_timeCorr (hf : IsCorrInput f) (hg : IsCorrInput g) :
    Continuous (timeCorr f g) := by
  obtain ⟨B, hB, h⟩ := hf.lip_timeCorr hg
  exact (LipschitzWith.of_dist_le_mul (K := ⟨B, hB.le⟩)
    (by simpa only [dist_eq_norm, Real.norm_eq_abs] using! h)).continuous

lemma IsCorrInput.integrable_sq (hf : IsCorrInput f) :
    Integrable (fun x => ‖f x‖ ^ 2) := by
  simpa only [norm_mul, Complex.norm_conj, add_zero, sq] using (hf.corr_integrable hf 0).norm

lemma norm_timeCorr_self_le (hf : Integrable (fun x => ‖f x‖ ^ 2)) (t : ℝ) :
    ‖timeCorr f f t‖ ≤ (timeCorr f f 0).re := by
  rw [timeCorr_zero, Complex.ofReal_re]
  calc
    _ ≤ ∫ x, (‖f x‖ ^ 2 + ‖f (x+t)‖ ^ 2) / 2 := by
      apply norm_integral_le_of_norm_le ((hf.add (hf.comp_add_right _)).div_const 2)
      refine .of_forall fun x => ?_
      rw [norm_mul, Complex.norm_conj]
      change _ ≤ (‖f x‖ ^ 2 + ‖f (x+t)‖ ^ 2) / 2
      linarith [sq_nonneg (‖f x‖ - ‖f (x+t)‖)]
    _ = _ := by
      rw [integral_div, integral_add hf (hf.comp_add_right _),
        integral_add_right_eq_self (fun x => ‖f x‖ ^ 2), add_self_div_two]

end OAI.NumberTheory.Langlands
