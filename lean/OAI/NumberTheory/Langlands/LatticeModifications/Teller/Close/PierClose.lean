module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PierLaw.Pier
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PierProof
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
import OAI.NumberTheory.Langlands.LatticeModifications.CloseSwitch
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BillingClose

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem pier : PierLaw := by
  have := DayLaw.proved
  have := PIT.Forge.DialLaw.proved
  have := PIT.Forge.burstLaw
  have := PIT.Forge.wheelLaw
  have := PIT.openWater
  have := PIT.harborCore
  have := PIT.keystoneLaw
  have := PIT.Upper.close
  have := DG.roofLaw
  have := PIT.gridLaw
  have : GridCredit := ⟨fun h => h.rich⟩
  have := haveSwitchgear
  have := Teller.Close.billing
  have := PIT.bareHand
  exact Teller.pierLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
