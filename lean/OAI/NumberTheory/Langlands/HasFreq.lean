module

public import OAI.NumberTheory.Langlands.EulerData.CountTest
public import OAI.NumberTheory.Langlands.EulerData.Spectrum
public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic

/-!
# Frequency measures and Euler data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open MeasureTheory Set
open scoped ContDiff

namespace EulerData

variable {F : Type} [Field F] [NumberField F]

/-- Before constructing a harmonic realization or proving integrality of frequencies. -/
structure HasFreq (D : EulerData F) (Z : Measure ℝ) (b : ℝ → ℕ) : Prop where
  bound : FrequencyBound Z
  poles : (Function.support b).Finite
  trace : ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
    D.trace h = poleTerms b h - ∫ t, angFT h t ∂Z

end EulerData


theorem FrequencyBound.count {Z : Measure ℝ} (h : FrequencyBound Z) {m : ℝ → ℕ}
    (hm : ∀ t, Z {t} = m t) :
    ∃ C : ℝ, ∀ T : ℝ, ∀ s : Finset ℝ, (∀ t ∈ s, |t - T| ≤ 1) →
      (∑ t ∈ s, (m t : ℝ)) ≤ C * Real.log (2 + |T|) := by
  obtain ⟨C,hC,hk⟩ := h.growth
  refine ⟨C, fun T s hs ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.log_nonneg (by linarith [abs_nonneg T])))]
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  simp only [ENNReal.ofReal_natCast, ← hm, sum_measure_singleton]
  refine (measure_mono ?_).trans (hk T)
  intro t ht
  obtain ⟨lo,hi⟩ := abs_le.mp (hs t ht)
  exact ⟨by linarith, by linarith⟩

namespace EulerData

variable {F : Type} [Field F] [NumberField F]
    {D : EulerData F} {Z : Measure ℝ} {m b : ℝ → ℕ}

theorem HasFreq.trace_atoms (h : D.HasFreq Z b) (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasSum (fun t ↦ Z.real {t} * angFT f t) (poleTerms b f - D.trace f) := by
  rw [h.trace f hf hc, sub_sub_cancel]
  simpa only [Complex.real_smul] using h.bound.hasSum_integral (h.bound.integrable_angFT hf hc)


theorem HasFreq.hasSpectrum (h : D.HasFreq Z b) (hm : ∀ t, Z {t} = m t) :
    D.HasSpectrum m b where
  b_finite := h.poles
  m_count := h.bound.count hm
  trace f hf hc := by
    have e := (h.trace_atoms f hf hc).tsum_eq
    simp only [Measure.real, hm, ENNReal.toReal_natCast, Complex.ofReal_natCast] at e
    rw [e]
    exact (sub_sub_cancel _ _).symm

end EulerData

end OAI.NumberTheory.Langlands
