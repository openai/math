module

public import OAI.NumberTheory.Langlands.LatticeModifications.WinterKit
import OAI.NumberTheory.Langlands.LatticeModifications.WinterAssembly
import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.BoilerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.ServiceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.LayoutClosure
import OAI.NumberTheory.Langlands.BT.CAT

/-! Winter closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  Boiler.broadcastKit Boiler.furnaceKit Custodian.serviceKit
  Campaign.warrantLaw_supply Campaign.recitalLaw_supply Campaign.haveLayout

public theorem winterKit : WinterKit := by
  exact winterAssembly

end OAI.NumberTheory.Langlands.LatticeModifications
