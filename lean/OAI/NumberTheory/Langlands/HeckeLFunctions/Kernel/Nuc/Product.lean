module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Property
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.ProductFuse
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic
import OAI.NumberTheory.Langlands.Schatten.TensorFinite

/-!
# The profile algebra

Paper 3 §28
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Wave K]

lemma FourierLaw.one_le (law : FourierLaw K) (ρ : UDual K) (t) : 1 ≤ weight ρ t := by
  have h : (1 : ℝ≥0∞) ≤ weight ρ t := by rw [law.formula]; exact le_self_add
  exact_mod_cast h

/-- Pointwise algebra, with equivalent submultiplicative norm for w'. -/
theorem WeightPrime.product (p : WeightPrime K) (law : FourierLaw K)
    {f g : TimeGroup K → ℂ}
    (hf : Test f) (af : weightedGauge K f < ⊤)
    (hg : Test g) (ag : weightedGauge K g < ⊤) :
    Test (f*g) ∧ weightedGauge K (f*g) < ⊤ ∧
      weightedGauge' K (f*g) ≤ weightedGauge' K f * weightedGauge' K g := by
  have := p.sFinite
  have pair : PairEstimate K := by
    apply pair_fusion
    intro ρ σ
    apply fuse
    intro x y
    have := FiniteDimensional.complete ℂ (Duo ρ σ)
    rw [← (isTraceClass_of_finite_dom (TensorProduct.mapL x y)).ofReal_traceNorm,
      traceNorm_mapL, ENNReal.ofReal_mul (traceNorm_nonneg _),
      (isTraceClass_of_finite_dom x).ofReal_traceNorm,
      (isTraceClass_of_finite_dom y).ofReal_traceNorm]
  have h := pair.mul ⟨hf, af, law.one_le⟩ ⟨hg, ag, law.one_le⟩
  obtain ⟨c,hc⟩ := p.compare.gauge
  refine ⟨hg.mul hf.cont, ((hc _).1.trans h).trans_lt (ENNReal.mul_lt_top ?_ ?_), h⟩
  · exact (hc _).2.trans_lt (ENNReal.mul_lt_top (by simp) af)
  · exact (hc _).2.trans_lt (ENNReal.mul_lt_top (by simp) ag)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
