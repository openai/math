module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland.Cafe
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland.Cake
import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.RepClosed
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-! Closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

theorem Garland.transferAPI : Garland.TransferAPI := by
  exact @Garland.transfer_of haveTrajectory haveRep haveBridge Engine.api

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

