module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.EarnAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.EarnProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ToolsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BillingClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem earn : Deposit.EarnLaw := by
  have := PIT.shadeTools
  have := Teller.Close.billing
  have := PIT.bareHand
  exact Teller.Deposit.earnLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
