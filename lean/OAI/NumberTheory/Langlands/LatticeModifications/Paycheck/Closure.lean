module

public import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck.Auditor
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.WashClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LumenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Twins
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.WageClosure

/-! Paycheck closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Paycheck

public theorem paycheckKit : PaycheckKit := by
  exact @from_wages Pillar.wageKit Mirror.boardKit PIT.lumenKit Custodian.looseKit
    Custodian.printingKit

end OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
