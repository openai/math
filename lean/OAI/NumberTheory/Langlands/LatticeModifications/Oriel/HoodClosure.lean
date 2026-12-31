module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Hood
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.HoodProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-! # Wiring: HoodAPI -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

attribute [local instance]
  XP.haveService
  PIT.Forge.DialLaw.proved
  PIT.bareHand
  PIT.Forge.burstLaw
  PIT.openWater
  PIT.keystoneLaw
  PIT.Upper.close

theorem hoodAPI : HoodAPI := by
  exact Oriel.hoodProof

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
