module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Integrated tails and convolution. -/

public section

namespace OAI.NumberTheory.Langlands.Normal

open MeasureTheory Set ProbabilityTheory

theorem splice (μ ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) :
    (∫ y, ν.real (Ici (x-y)) ∂μ) = (μ ∗ ν).real (Ici x) := by
  have M : Monotone (fun y => ν (Ici (x-y))) := fun _ _ h =>
    measure_mono <| Ici_subset_Ici.mpr (sub_le_sub_left h _)
  simp only [measureReal_def]
  rw [integral_toReal M.measurable.aemeasurable (by simp [measure_lt_top]),
    Measure.conv, Measure.map_apply measurable_add measurableSet_Ici,
    Measure.prod_apply (measurableSet_Ici.preimage measurable_add)]
  congr 1
  apply lintegral_congr
  intro y
  congr 1
  ext z
  change x - y ≤ z ↔ x ≤ y + z
  exact sub_le_iff_le_add'

theorem splice_gaussian (a b : NNReal) (x : ℝ) :
    (∫ y, (gaussianReal 0 b).real (Ici (x-y)) ∂gaussianReal 0 a) =
      (gaussianReal 0 (a+b)).real (Ici x) := by
  rw [splice, gaussianReal_conv_gaussianReal, add_zero]

end OAI.NumberTheory.Langlands.Normal
