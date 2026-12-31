module

public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.PNT.ClosureChebotarev
import OAI.NumberTheory.Langlands.PNT.DensityProof

/-!
# Density closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

theorem frobeniusDensity : FrobeniusDensity := by
  exact @density_of chebotarev

end OAI.NumberTheory.Langlands.PNT
