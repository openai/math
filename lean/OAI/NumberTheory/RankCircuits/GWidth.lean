module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gwidth (s : Finset E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ g, ⨆ x : s, ⟪(x:E),g⟫ ∂(stdGaussian E)

end OAI.NumberTheory.RankCircuits
