module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Appoints
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.RollCall
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.TreasuryClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.WhistleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.CouponClosure

/-!
# Appoints closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

attribute [local instance]
  treasuryKit Custodian.whistleKit Custodian.printingKit Custodian.couponKit

theorem appointsKit : AppointsKit := by
  exact AppointsKit.build

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
