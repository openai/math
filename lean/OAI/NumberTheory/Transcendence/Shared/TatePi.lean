module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
import Mathlib.Analysis.Complex.IsIntegral

/-! Switching between π and the Tate period. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

theorem I_mem_field (K : IntermediateField qbar ℂ) : Complex.I ∈ K :=
  K.algebraMap_mem ⟨Complex.I, Complex.isIntegral_I ℚ⟩

theorem tatePeriod_mem_iff_pi (K : IntermediateField qbar ℂ) :
    tatePeriod ∈ K ↔ (Real.pi : ℂ) ∈ K := by
  constructor
  · intro h
    rw [show (Real.pi : ℂ) = (tatePeriod / Complex.I) / 2 by
      rw [tatePeriod, mul_div_cancel_right₀ _ Complex.I_ne_zero]; ring]
    exact K.div_mem (K.div_mem h (I_mem_field K)) (by simp)
  · exact fun h => K.mul_mem (K.mul_mem (by simp) h) (I_mem_field K)

end OAI.NumberTheory.Transcendence
