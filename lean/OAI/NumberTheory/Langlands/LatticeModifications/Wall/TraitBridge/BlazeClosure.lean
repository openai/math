module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Blaze
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Verdict
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Admission

/-! Blaze closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

public theorem polyBlaze : PolyBlaze := by
  exact polyBlaze_of_admission Model.admission Model.autoMap Model.literal

public theorem blaze : Blaze := by
  exact blaze_of_algebraization polyBlaze algebraization

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
