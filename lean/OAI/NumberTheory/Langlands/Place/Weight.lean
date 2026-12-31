module

public import OAI.NumberTheory.Langlands.PlacesLocal

/-!
# Place weights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Place

variable {K : Type} [Field K] [NumberField K]

/-- Absolute local degree divided by the number field degree. -/
def weight (v : Place K) : ℝ :=
  (absDegree v.Comp : ℝ) / Module.finrank ℚ K

lemma weight_pos (v : Place K) : 0 < v.weight :=
  div_pos (Nat.cast_pos.mpr (absDegree_pos _))
    (Nat.cast_pos.mpr Module.finrank_pos)

end OAI.NumberTheory.Langlands.Place
