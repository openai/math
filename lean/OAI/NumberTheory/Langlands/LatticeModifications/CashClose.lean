module

public import OAI.NumberTheory.Langlands.LatticeModifications.CashLaw

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SquareProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CureProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Account
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CloseSlab
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.CloseTill
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SunnyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure

/-! Closure: cash -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem cashLaw : CashLaw := by
  let := DG.roofLaw
  let := PIT.Upper.close
  let := Price.InitialAPI.proved
  let := Test.tariffLaw
  let := Test.slabLaw
  let := havePushLaw
  let := tillLaw
  let := countsLaw
  let := PIT.GlimmerAPI.proved
  let := PIT.ReliefAPI.byGlimmer
  have := PIT.cureAPI
  have := PIT.squareAPI
  exact Wall.Counter.account

end OAI.NumberTheory.Langlands.LatticeModifications
