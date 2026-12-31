module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Positive
import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Supply
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! Pricing Supply -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

attribute [local instance] DG.moritaLaw

theorem powerSupply : TariffProof.Supply := by
  exact TariffProof.supply

end OAI.NumberTheory.Langlands.LatticeModifications.Test
