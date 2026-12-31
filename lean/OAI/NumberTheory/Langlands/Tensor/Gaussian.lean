module

public import OAI.NumberTheory.Langlands.Tensor.WidthDefs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import all OAI.NumberTheory.Langlands.Tensor.WidthDefs

/-! # Formula exposing `meanWidth` with a supplied Borel instance -/

public section
namespace OAI.NumberTheory.Langlands.Tensor

open ProbabilityTheory MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem meanWidth_eq [m : MeasurableSpace E] [BorelSpace E] (s : Finset E) :
    meanWidth s = Real.sqrt (2 * Real.pi) * ∫ u, suppFun s u ∂(stdGaussian E) := by
  have hm : m = borel E := BorelSpace.measurable_eq
  subst m
  rfl

end OAI.NumberTheory.Langlands.Tensor
