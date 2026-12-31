module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Foundation.TransplantAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Establish
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure

/-!
# Transplant criteria: closing assumptions
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

public theorem Foundation.proved : Foundation := by
  exact @establish_foundation haveCanvasLaw Test.operatorLaw DayLaw.proved haveCastLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
