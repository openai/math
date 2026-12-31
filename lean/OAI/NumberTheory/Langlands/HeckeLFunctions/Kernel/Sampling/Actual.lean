module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Vague
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Cycle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Weak
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Witness
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic

/-!
# Spectral sampling laws in cycles

Paper 3, nuclear criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling

open FundamentalCurve _root_.MeasureTheory
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]

/-- The frequency measure counts copies; in cycles it satisfies the strong sampling laws. -/
structure Actual (H : HilbRep (TimeGroup K)) : Prop where
  laws : Strong (Nuc.weight (K := K)) Nuc.samples
  counts : ∃ d : H.TimeDecomp, ∀ ρ : UDual K,
    Wave.freq ρ = Measure.sum (fun t ↦ (d.mult (ρ, t) : ℝ≥0∞) • Measure.dirac t)

lemma actual [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] [Wave.Laws K]
    (e : Energy.Estimates K) (mw : Moderate (Nuc.weight (K := K)))
    (H : HilbRep (TimeGroup K)) [Wave.Realizes H] :
    Actual H where
  laws := (Nuc.weak Wave.Laws.spectral e (fun _ _ ↦ Nuc.good _ _)).strong mw
  counts := by
    refine ⟨Wave.decomp H, fun ρ ↦ (Wave.Laws.spectral.bound ρ).eq_sum.trans ?_⟩
    have eq (t) := Wave.freq_eq_mult H (ρ, t)
    simp only at eq
    simp_rw [eq]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling
