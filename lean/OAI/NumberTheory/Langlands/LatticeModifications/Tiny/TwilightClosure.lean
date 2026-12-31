module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Twilight
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Wages
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.PierClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BillingClose

/-!
# Closure of Twilight
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

public theorem twilight : Twilight := by
  exact @twilight_of PIT.openWater PIT.harborCore Teller.Close.pier Teller.Close.billing

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
