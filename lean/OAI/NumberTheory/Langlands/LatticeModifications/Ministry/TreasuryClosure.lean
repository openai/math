module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Treasury
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.TreasuryKit.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PeriodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.CouponClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.SpringClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.CloseSwap
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.CloseBank

/-!
# Treasury closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

attribute [local instance]
  Custodian.printingKit Custodian.periodKit Custodian.couponKit
  Pillar.springKit PIT.openWater Clerk.swapKit Clerk.bankKit

theorem treasuryKit : TreasuryKit := by
  exact TreasuryKit.build

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
