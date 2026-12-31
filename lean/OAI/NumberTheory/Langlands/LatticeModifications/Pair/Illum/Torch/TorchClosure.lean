module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Torch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.TorchProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Calibration.FlashAPI.FlashClosure

/-! # Closure for Torch (in an installation's ambient context) -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

public theorem Torch.proved [Serre.Available.{0}] [DG.Db.Law] : Torch := by
  exact torch Calibration.FlashAPI.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
