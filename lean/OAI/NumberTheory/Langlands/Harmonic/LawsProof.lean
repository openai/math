module

public import OAI.NumberTheory.Langlands.FlowLaws
public import OAI.NumberTheory.Langlands.FlowLine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.AllTests
import OAI.NumberTheory.Langlands.HilbRep.PureSpectrum.Generator
import OAI.NumberTheory.Langlands.HarmonicDense
import OAI.NumberTheory.Langlands.Harmonic.Supertrace
import OAI.NumberTheory.Langlands.HilbRep.PureSpectrum.SmoothPulse
import OAI.NumberTheory.Langlands.TimeMultLemmas
import OAI.NumberTheory.Langlands.HasFreq
import OAI.NumberTheory.Langlands.FreqInd
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.SpectralTime

/-!
# Proof of the flow laws from realized spectral masses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open FundamentalCurve Wave

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]
  (H : Harmonic K) [MassLaws H]
  (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E] (hu : E.Unitary)
  (hb : ∀ ρ : UDual K, FrequencyBound (freq ρ))
  [Realizes H.toHilbRep] [IsTopologicalGroup K] [CompactSpace K]

include hu hb

theorem pureSpectrum (d) : (H.flow d B E).PureSpectrum (weight d) where
  sum := H.lineSum (decomp _) d B E hu
  finite t := (H.lineMass d B E hu t).finite
  count := by
    let X := (E.parameter hu).dual
    by_cases hd : d = 1
    · subst d
      have h : FrequencyBound (freqSub B X) := by
        rw [← freqTime_ind]
        exact frequencyBound_combine hb _
      exact h.count (fun t => (H.lineDim_one B E hu t).symm)
    refine ⟨X.dim / Real.log 2, fun T s _ => ?_⟩
    simp_rw [H.lineDim_even d B E hu hd]
    apply le_trans (b := (X.dim : ℝ))
    · exact_mod_cast X.sum_timeMult_le s
    · rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (le_add_of_nonneg_right (abs_nonneg T)))
        (Nat.cast_nonneg _)

theorem flowLaw (d) : (H.flow d B E).FlowLaw (weight d) := by
  have h := H.pureSpectrum B E hu hb d
  exact ⟨h, h.smoothPulse, h.hasGenerator⟩

omit hu in
theorem flowLaws [BorelSpace K] [AllTests H.toHilbRep] : FlowLaws H where
  law d B E _ hu := H.flowLaw B E hu hb d
  supertrace B E _ hu _ hh hc :=
    H.flow_supertrace B E hu hh hc (fun d => (H.flowLaw B E hu hb d).traceClass hh hc)

end OAI.NumberTheory.Langlands.Harmonic
