module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Westerly
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WhippedLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

/-!
# Seam closure
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem seamLaw : SeamLaw := by
  let := readingAPI
  exact whippedLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
