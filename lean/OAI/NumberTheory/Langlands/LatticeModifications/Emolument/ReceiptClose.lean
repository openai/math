module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.CashOut
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Close
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

/-! # Receipt closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

theorem receiptLaw : ReceiptLaw := by
  let := actLaw
  let := DayLaw.proved
  let := Lab.BookLaw.proved
  let := sealLaw
  let := haveMintLaw
  let := Teller.imprintLaw
  exact issueReceipts

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
