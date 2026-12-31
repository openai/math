module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Sell
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.SellProof
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.CashClose
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CloseSlab
import OAI.NumberTheory.Langlands.BookClose

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem sell : SellLaw := by
  have := haveCanvasLaw
  have := haveCastLaw
  have := Teller.Close.deposit
  have := cashLaw
  have := havePushLaw
  have := Test.slabLaw
  have := Price.InitialAPI.proved
  exact Teller.sellLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
