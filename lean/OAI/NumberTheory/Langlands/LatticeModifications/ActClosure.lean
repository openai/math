module

public import OAI.NumberTheory.Langlands.LatticeModifications.Act
import OAI.NumberTheory.Langlands.LatticeModifications.Acting
import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.BoilerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.ServiceClosure

/-! Closure of ActKit. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem actKit : ActKit := by
  exact @acting Boiler.broadcastKit Custodian.serviceKit

end OAI.NumberTheory.Langlands.LatticeModifications
