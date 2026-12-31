module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Token

/-!
Positive widths in a face.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

/-- Nonnegative rational width supported in the face, somewhere
strictly positive in each slot of the face. -/
structure White (F : Face) (x : Col → ℚ) : Prop where
  supports : F.supports x
  nonneg : 0 ≤ x
  positive : ∀ r ∈ F.slots, ∃ k, 0 < x (r,k)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
