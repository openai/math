module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Drive
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.DriverProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.WageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.CloseReceipts
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.CloseVehicle

/-!
# Drive activation
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak

attribute [local instance]
  Pillar.wageKit
  PIT.harborCore PIT.bidLaw
  PIT.Forge.wheelLaw PIT.Forge.burstLaw
  PIT.gridLaw DG.roofLaw
  PIT.Upper.close
  Bakery.kit_closed Bakery.receipts vehicleLaw

theorem driveLaw : DriveLaw := by
  exact driver

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
