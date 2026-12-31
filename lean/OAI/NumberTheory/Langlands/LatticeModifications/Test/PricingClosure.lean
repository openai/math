module

public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.TesterMain
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PowerSupplyClosure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.Probe.Closure

/-! Tester pricing closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

attribute [local instance]
  DG.roofLaw
  powerSupply

theorem operatorLaw : OperatorLaw := by
  exact TariffProof.operator

theorem pianoLaw [Probe.PricingAPI] : PianoLaw := by
  exact TariffProof.piano

theorem tariffLaw : TariffLaw := by
  exact TariffProof.tariff

end OAI.NumberTheory.Langlands.LatticeModifications.Test
