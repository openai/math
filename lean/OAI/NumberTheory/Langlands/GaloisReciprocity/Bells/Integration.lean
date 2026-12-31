module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Cost
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Estimate integrated against a Fourier window -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open MeasureTheory
open scoped Real ContDiff

def window (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ s, (f s : ℂ) * Complex.exp (-Complex.I * t * s)

def test (f u : ℝ → ℝ) (t : ℝ) : ℝ := ‖window f t‖ ^ 2 * u t / (2 * π)

def area (f u : ℝ → ℝ) : ℝ := ∫ t, test f u t

variable {f u v : ℝ → ℝ}

open scoped FourierTransform in
private lemma rapid_window (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ g : SchwartzMap ℝ ℂ, window f = g := by
  let s := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf)
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 ((2 * π)⁻¹) (by positivity))
  use (𝓕 s).compCLMOfContinuousLinearEquiv ℝ e
  ext t
  change window f t = (𝓕 s) (t * (2 * π)⁻¹)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  change _ * _ = _ • (f x : ℂ)
  rw [smul_eq_mul, mul_comm, Real.inner_apply]
  congr 2
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

lemma Gentle.integrable (hu : Gentle u)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Integrable (test f u) := by
  obtain ⟨g,hg⟩ := rapid_window hf hc
  have h : Integrable (fun t => ‖g t‖ * u t) := by
    obtain ⟨C,hC⟩ := hu.growth
    apply (((g.integrable_pow_mul volume 0).add
      (g.integrable_pow_mul volume 1)).const_mul C).mono'
    · exact (g.continuous.norm.mul hu.continuous).aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, norm_norm, Real.norm_eq_abs]
      apply le_trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))
      rw [← Real.norm_eq_abs t]
      simp only [Pi.add_apply]
      exact le_of_eq (by ring)
  unfold test
  simp only [hg, sq, mul_assoc]
  refine (h.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 g)
    g.continuous.norm.aestronglyMeasurable ?_).div_const _
  filter_upwards with t
  rw [norm_norm]
  exact g.norm_le_seminorm ℝ t

lemma Estimate.integrated (h : Estimate v u)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (test f u) ∧ Integrable (test f v) ∧ area f u ≤ area f v := by
  have h₁ := h.gentle.integrable hf hc
  have h₂ := h.upper.integrable hf hc
  refine ⟨h₁, h₂, integral_mono h₁ h₂ fun t => ?_⟩
  unfold test
  gcongr
  exact h.bound _

/-- Absolute integrability in the window definition. -/
lemma window_integrable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (t : ℝ) :
    Integrable (fun s : ℝ => (f s : ℂ) * Complex.exp (-Complex.I * t * s)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (Complex.continuous_ofReal.comp hf.continuous).mul (by fun_prop)
  · exact (hc.comp_left Complex.ofReal_zero).mul_right

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells
