module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Standard Gaussian laws with the zero default
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace OAI.Probability.Langlands

open MeasureTheory.Langlands

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Push the coordinate Gaussian through the standard orthonormal basis.
For an arbitrary σ-algebra on `E`, use the release's zero default. -/
def stdGaussianOrZero : Measure E :=
  mapOrZero (fun x : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i, x i • stdOrthonormalBasis ℝ E i)
    (Measure.pi (fun _ ↦ gaussianReal 0 1))

instance : IsFiniteMeasure (stdGaussianOrZero E) := by
  unfold stdGaussianOrZero
  infer_instance

theorem stdGaussianOrZero_eq [BorelSpace E] : stdGaussianOrZero E = stdGaussian E :=
  mapOrZero_eq_map (Continuous.measurable (by fun_prop)).aemeasurable

end OAI.Probability.Langlands

end
end

