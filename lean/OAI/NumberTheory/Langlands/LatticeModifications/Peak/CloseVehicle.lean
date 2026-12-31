module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Vehicle

import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleProof
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Close
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-! Peak vehicle closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak

public theorem vehicleLaw : VehicleLaw := by
  exact @Arena.vehicleProof Bakery.kit_closed PIT.harborCore PIT.openWater

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
