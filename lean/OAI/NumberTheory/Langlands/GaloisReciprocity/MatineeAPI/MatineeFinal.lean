module

public import OAI.NumberTheory.Langlands.Matinee
import OAI.NumberTheory.Langlands.GaloisReciprocity.MatineeAPI.Matinee

/-!
# Final theorem for `MatineeAPI`
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

public theorem MatineeAPI.proved : MatineeAPI := by
  exact MatineeAPI.assembled

end OAI.NumberTheory.Langlands.GaloisReciprocity
