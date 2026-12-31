module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Scalar simplex response of a search route. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

variable {ι : Type*} [Fintype ι]

/-- Expected response at strike `a` with meter vector `V`. By division convention, zero
meters suppress a coordinate (i.e., they represent an infinite meter, not a vanishing one). -/
def response (V : ι → ℝ) (a : ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : ι → ℝ) 1, max (1 - a - ∑ i, u i / V i) 0

def responsePow (n : ℕ) (V : ι → ℝ) (a : ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : ι → ℝ) 1, (max (1 - a - ∑ i, u i / V i) 0) ^ (n + 1)

end OAI.NumberTheory.Langlands.Search
