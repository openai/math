module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.SummitClosure

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

public theorem heights : Heights := by
  intro _ _ _ M τ h s t
  obtain ⟨x⟩ := heights_sharp M τ h s t
  exact ⟨x.toHeightPack⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
