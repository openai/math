module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Clock

/-!
# High layout addresses

A prescription in the arithmetic state for Period.
Each gives a layout on one common marker batch.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

@[ext]
structure Harbor (P : Spread) where
  /-- Approximate base label. -/
  g : AbsGal P.F
  /-- Shift for high sheet interval. -/
  j : ℕ
  /-- Translation of actual base labels on the left (need not have degree `j`). -/
  h : AbsGal P.L

noncomputable instance (P : Spread) : Inhabited (Harbor P) := ⟨⟨1, 0, 1⟩⟩

abbrev Run.Ship (r : Run) := ℕ → Harbor r.P

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
