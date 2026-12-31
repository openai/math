module

public import Mathlib.Analysis.Distribution.TemperateGrowth

import OAI.Analysis.Langlands.AngularFourierInversion
public import OAI.Analysis.Langlands.LaplaceDecay
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Rapid decay
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open MeasureTheory
open scoped Real ContDiff
def Quick (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C, ∀ t, (1+|t|)^n * f t ≤ C

namespace Quick

open Analysis.Langlands

variable {f g : ℝ → ℝ}

lemma zero : Quick (fun _ => 0) := fun _ => ⟨0,by simp⟩

lemma mono (hg : Quick g) (h : ∀ t, f t ≤ g t) : Quick f := by
  intro n
  obtain ⟨c,hc⟩ := hg n
  exact ⟨c,fun t => le_trans (mul_le_mul_of_nonneg_left (h t) (by positivity)) (hc t)⟩

lemma add (hf : Quick f) (hg : Quick g) : Quick (fun t => f t + g t) := by
  intro n
  obtain ⟨c,hc⟩ := hf n
  obtain ⟨d,hd⟩ := hg n
  exact ⟨c+d,fun t => by rw [mul_add]; exact add_le_add (hc t) (hd t)⟩

lemma mul (hf : Quick f) {c : ℝ} (hc : 0 ≤ c) : Quick (fun t => c * f t) := by
  intro n
  obtain ⟨d,hd⟩ := hf n
  exact ⟨c*d,fun t => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hd t) hc⟩

lemma weight (hf : Quick f) (k : ℕ) : Quick (fun t => (1+|t|)^k * f t) := by
  intro n
  simpa only [←mul_assoc,←pow_add] using hf (n+k)

lemma flip (hf : Quick f) : Quick (fun t => f (-t)) := by
  intro n
  obtain ⟨d,hd⟩ := hf n
  exact ⟨d,fun t => by simpa using hd (-t)⟩

variable {μ : Measure ℝ} [μ.HasTemperateGrowth]

lemma dominator (hf : Quick f) :
    ∃ g : ℝ → ℝ, Integrable g μ ∧ ∀ t, f t ≤ g t := by
  obtain ⟨c,hc⟩ := hf μ.integrablePower
  refine ⟨_,μ.integrable_pow_neg_integrablePower.const_mul c,fun t => ?_⟩
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀' (by positivity)).mpr (hc t)

lemma integrable {X : Type*} [NormedAddCommGroup X] {u : ℝ → X}
    (hf : Quick (fun t => ‖u t‖)) (hm : AEStronglyMeasurable u μ) :
    Integrable u μ := by
  obtain ⟨g,hg,h⟩ := hf.dominator (μ := μ)
  exact hg.mono' hm (Filter.Eventually.of_forall h)

lemma ft {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    Quick (fun t => ‖angFT u t‖) := by
  intro n
  obtain ⟨c,hc⟩ := laplace_decay_of_compact (n := n) (hu.of_le (WithTop.coe_le_coe.mpr le_top)) hk 0 0
  exact ⟨c,fun t => by simpa [angFT] using hc (Complex.I*t) (by simp)⟩

open scoped FourierTransform in
lemma smooth {u : ℝ → ℂ} (hu : Quick (fun t => ‖angFT u t‖))
    (hc : Continuous u) (hk : HasCompactSupport u) : ContDiff ℝ ∞ u := by
  have ha : ContDiff ℝ ∞ (𝓕 (angFT u)) := by
    apply Real.contDiff_fourier
    intro n _
    refine integrable ((hu.weight n).mono (fun t => ?_)) (by fun_prop)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    gcongr
    linarith
  have hi : Integrable (angFT u) := hu.integrable (by fun_prop)
  have e : u = fun x => (2*π)⁻¹ • 𝓕 (angFT u) ((-(2*π))⁻¹ * -x) := by
    funext x
    rw [←angFT_eq_fourier,
      angFT_inversion (hc.integrable_of_hasCompactSupport hk) hi hc.continuousAt,
      inv_smul_smul₀ (by positivity)]
  rw [e]
  have hc' : ContDiff ℝ ∞ (fun _ : ℝ => (2*π)⁻¹) := contDiff_const
  exact hc'.smul (ha.comp (show ContDiff ℝ ∞ (fun x => (-(2*π))⁻¹ * -x) by fun_prop))

end Quick

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
