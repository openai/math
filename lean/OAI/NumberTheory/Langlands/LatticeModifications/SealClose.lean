module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.RecipeSpec
import OAI.NumberTheory.Langlands.DG.DeepClose

/-!
# Seal law closure
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem sealLaw : SealLaw := by
  have := DG.moritaLaw
  have := DG.strictifyLaw
  constructor
  intro B m c
  obtain ⟨_,h,_⟩ := SealRig.literal_exists c
  exact ⟨_,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications
