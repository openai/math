module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Ribbon
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Eclair
import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.RepClosed
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-! Closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

theorem Tiara.transferAPI : Tiara.TransferAPI := by
  exact @Tiara.transfer_of haveTrajectory haveRep haveBridge Engine.api

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

