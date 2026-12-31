module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Beacon
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.BeaconProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Calibration.FlashAPI.FlashClosure
import OAI.NumberTheory.Langlands.Calibration.LocalClosure
import OAI.NumberTheory.Langlands.Price.DeformationClosure

/-! # Closure for Beacon -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

public theorem Beacon.proved [Serre.Available.{0}] [DG.Db.Law]
    (H : Ac.{0}) [Tensor H] [Abel H] [Measured H] : Beacon H := by
  have := Price.deformation_closed
  exact beacon H fun h => ⟨Calibration.FlashAPI.proved h, Calibration.local_closed h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
