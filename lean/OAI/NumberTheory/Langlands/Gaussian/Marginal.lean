module

public import OAI.NumberTheory.Langlands.GaussianBasic
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Exponential bounds without joint Gaussianity
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands


namespace Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {v w : ℝ≥0}

lemma hasSubgaussianMGF (h : HasLaw X (gaussianReal 0 v) μ) :
    HasSubgaussianMGF X v μ where
  integrable_exp_mul := integrable_exp_of_map h.hasGaussianLaw
  mgf_le t := by simp [mgf_gaussianReal h]

set_option backward.isDefEq.respectTransparency.types false in
/-- MGF bound from Gaussian marginals; no joint Gaussian hypothesis. -/
lemma exp_le_of_marginals (hX : HasLaw X (gaussianReal 0 v) μ)
    (hY : HasLaw Y (gaussianReal 0 w) μ) (a b : ℝ) :
    Integrable (fun ω ↦ Real.exp (a * X ω + b * Y ω)) μ ∧
      ∫ ω, Real.exp (a * X ω + b * Y ω) ∂μ ≤
        Real.exp ((|a| * √v + |b| * √w) ^ 2 / 2) := by
  have := hX.isProbabilityMeasure
  have h := ((hasSubgaussianMGF hX).const_mul a).add ((hasSubgaussianMGF hY).const_mul b)
  constructor
  · simpa only [one_mul] using h.integrable_exp_mul 1
  · rw [← Real.sqrt_sq_eq_abs a, ← Real.sqrt_sq_eq_abs b]
    simpa [mgf] using! h.mgf_le 1

end Gaussian

end OAI.NumberTheory.Langlands
