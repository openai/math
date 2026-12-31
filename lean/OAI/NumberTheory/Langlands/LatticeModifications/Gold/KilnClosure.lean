module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Kiln
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Forge
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.SaloonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PeriodClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

theorem kiln : Kiln := by
  have := Custodian.printingKit
  have := Custodian.periodKit
  exact kiln_of saloon

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
