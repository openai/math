module

public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.BillingProof
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.CloseReceipts
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.WageClosure

/-! Closure interface. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem billing : Deposit.BillingLaw := by
  let := Pillar.wageKit
  let := Bakery.kit_closed
  let := Bakery.receipts
  exact Deposit.billingLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
