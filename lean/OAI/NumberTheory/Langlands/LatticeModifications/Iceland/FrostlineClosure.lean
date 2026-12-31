module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iceland.Frostline
import OAI.NumberTheory.Langlands.LatticeModifications.Iceland.FrostlineProof
import OAI.NumberTheory.Langlands.Law.CoreClosure

/-! # Activation of Frostline -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iceland

public theorem frostline [Serre.Available.{0}] [DG.Db.Law] : Frostline := by
  exact first_frost

end OAI.NumberTheory.Langlands.LatticeModifications.Iceland
