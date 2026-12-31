module

public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
import OAI.NumberTheory.Langlands.TilingProof
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.LieChart

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem haveOkLie : HaveOkLie := by
  let := Plaque.tiling
  exact ⟨fun S => S.recipe_lie⟩

end OAI.NumberTheory.Langlands.LatticeModifications
