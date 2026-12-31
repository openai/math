module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Grain
public import OAI.Analysis.Langlands.FourierDefs
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import OAI.Analysis.Langlands.LaplaceDecay
import OAI.Analysis.Langlands.AngularFourierInversion

/-!
Changing the test via Fourier inversion.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open Analysis.Langlands

open MeasureTheory Real
open Complex (I)
open scoped ContDiff

variable {ψ : ℝ → ℂ}

lemma toll (hc : Continuous ψ) (hs : HasCompactSupport ψ)
    (hi : Integrable (fun t => ‖angFT ψ t‖ * logCost t)) :
    Toll ψ (∫ u, ‖angFT ψ u‖ * logCost u) := by
  have hψ : Integrable ψ := hc.integrable_of_hasCompactSupport hs
  have hcont := continuous_angFT ψ
  have h₁ : Integrable (angFT ψ) :=
    hi.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun u => le_mul_of_one_le_right (norm_nonneg _) (one_le_logCost u))
  let b := fun u => (2*π)⁻¹ • angFT ψ u
  have hc' : Continuous b := by unfold b; fun_prop
  have h u : ‖b u‖ * logCost u ≤ ‖angFT ψ u‖ * logCost u := by
    have := one_le_logCost u
    rw [show ‖b u‖ = (2*π)⁻¹ * ‖angFT ψ u‖ by
      unfold b; rw [norm_smul, Real.norm_of_nonneg (by positivity)]]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith [two_le_pi]))
  have hb : Integrable (fun u => ‖b u‖ * logCost u) := by
    apply hi.mono' ((hc'.norm.mul continuous_logCost).aestronglyMeasurable)
    filter_upwards with u
    have := one_le_logCost u
    change ‖‖b u‖ * logCost u‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact h u
  refine ⟨b, hc', hb, integral_mono hb hi h, fun y => ?_⟩
  nth_rw 1 [← inv_smul_smul₀ (show (2*π) ≠ 0 by positivity) (ψ y)]
  rw [← angFT_inversion hψ h₁ hc.continuousAt, angFT, laplace, ← integral_smul]
  congr 1
  funext u
  unfold b
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  ring_nf

theorem transfer {a : FinPlace ℚ → ℂ} {φ ψ : ℝ → ℂ}
    (hφ : HasCompactSupport φ) (hc : Continuous ψ) (hs : HasCompactSupport ψ)
    (hi : Integrable (fun t => ‖angFT ψ t‖ * logCost t)) (x : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (he : ∀ t, ‖signal a φ t x‖ ≤ M * logCost t) (t : ℝ) :
    ‖signal a (φ * ψ) t x‖ ≤ (∫ u, ‖angFT ψ u‖ * logCost u) * M * logCost t :=
  (toll hc hs hi).transfer hφ x hM he t

lemma integrable_angFT_cost (hs : HasCompactSupport ψ) (hd : ContDiff ℝ ∞ ψ) :
    Integrable (fun t => ‖angFT ψ t‖ * logCost t) := by
  have hcont := continuous_angFT ψ
  obtain ⟨C,hC⟩ := laplace_decay_of_compact (n := 3)
    (hd.of_le (WithTop.coe_le_coe.mpr le_top)) hs 0 0
  refine ((integrable_one_add_norm (r := 2) (by simp)).const_mul (2*C)).mono'
    ((hcont.norm.mul continuous_logCost).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  have := one_le_logCost t
  rw [Real.norm_of_nonneg (by positivity), rpow_neg (by positivity), rpow_two,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have ht : logCost t ≤ 2*(1+‖t‖) := by
    unfold logCost
    rw [Real.norm_eq_abs]
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 2 + |t|), abs_nonneg t]
  have h := hC (I*t) (by simp)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, ← angFT] at h
  calc
    _ ≤ ‖angFT ψ t‖ * (2*(1+‖t‖)) * _ := by gcongr
    _ ≤ _ := by linarith

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
