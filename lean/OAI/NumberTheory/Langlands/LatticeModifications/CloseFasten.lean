module

public import OAI.NumberTheory.Langlands.LatticeModifications.FastenLaw.Fasten
import OAI.NumberTheory.Langlands.LatticeModifications.Hasp
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden

/-! # Fixture closure -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Depends on Eden closure. -/
theorem haveFastenLaw : FastenLaw := by
  exact @hasp haveEdenLaw

end OAI.NumberTheory.Langlands.LatticeModifications
