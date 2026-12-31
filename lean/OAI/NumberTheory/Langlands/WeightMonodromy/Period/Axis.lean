module

public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-- Coordinates on the test space (and period space), order (column,row) as in
`Matrix.vec`. -/
abbrev Axis (d : ℕ) := Fin d × Fin d

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
