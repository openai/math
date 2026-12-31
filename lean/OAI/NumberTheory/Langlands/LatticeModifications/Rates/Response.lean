module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Response of an endpoint to a probe

Paper 4, §36 (rates:response). The response can be used with any consistent
scale. In **physical** (unrescaled) metric units, our main convention,
argument `T` is duration divided by `M²`, to give exactly the response of
the manuscript. No sign convention switch here: moving from `o` towards
`x` gives a positive response.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

variable {X : Type*} [Dist X]

/-- Response at endpoint `x` for effective duration `T`. -/
def response (x : X) (T : ℝ) (o b : X) : ℝ :=
  (dist o x ^ 2 - dist b x ^ 2) / (2 * T)

@[simp]
theorem response_same (x : X) (T : ℝ) (o : X) : response x T o o = 0 := by
  simp [response]

theorem response_add (x : X) (T : ℝ) (o b c : X) :
    response x T o b + response x T b c = response x T o c := by
  simp [response, ← add_div]

theorem response_antisymm (x : X) (T : ℝ) (o b : X) :
    response x T o b = -response x T b o :=
  eq_neg_of_add_eq_zero_left (by rw [response_add, response_same])

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
