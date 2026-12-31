module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rekindle
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RekindleProof
import OAI.NumberTheory.Langlands.Calibration.LocalClosure
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Price.DeformationClosure

/-! # Closure for `Rekindle` -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

public theorem Rekindle.proved [Serre.Available.{0}] [DG.Db.Law] : Rekindle := by
  have := Price.deformation_closed
  exact rekindle Calibration.local_closed

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
