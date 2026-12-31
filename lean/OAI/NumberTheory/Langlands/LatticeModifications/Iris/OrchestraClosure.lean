module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Orchestra
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.SpringClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PeriodClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.RecoveryClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.VisibilityClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Swan.IrisEWClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Musicians

/-! # Warranties closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

public theorem orchestra : Orchestra := by
  have := Pillar.springKit
  have := Custodian.periodKit
  have := Custodian.printingKit
  have := Custodian.recoveryKit
  have := visibility
  have := Swan.kit
  have := PIT.openWater
  exact musicians

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
