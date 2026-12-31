module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Jeweler
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Fixed
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PeriodClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

theorem jeweler : Jeweler := by
  have := haveLocale
  have := Custodian.printingKit
  have := Custodian.periodKit
  exact jeweler_of

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
