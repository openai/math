module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Gaussian mean width -/

public section
noncomputable section

open scoped RealInnerProductSpace

namespace OAI.NumberTheory.Langlands.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function at a vector (default zero on the empty set). -/
@[expose] def suppFun (s : Finset E) (u : E) : ℝ :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪u, x⟫) else 0

open ProbabilityTheory MeasureTheory in
/-- Mean width of a finite set in Euclidean space, normalized to agree
with length for a two-point set. See Paper 1 §“The geometric
and local tensor functionals”. -/
def meanWidth [FiniteDimensional ℝ E] (s : Finset E) : ℝ :=
  letI : MeasurableSpace E := borel E
  Real.sqrt (2 * Real.pi) * ∫ u, suppFun s u ∂(stdGaussian E)

end OAI.NumberTheory.Langlands.Tensor
