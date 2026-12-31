module

public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.PNT.Price
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.PNT.ClosureChebotarev
import OAI.NumberTheory.Langlands.PNT.SharpPrime
import OAI.NumberTheory.Langlands.PNT.OnLine
import OAI.NumberTheory.Langlands.PNT.ClosureEuler

/-!
# SharpChebotarev closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

attribute [local instance] DiffEst.inputs chebotarev eulerPNT sharpPrimeTheorem

theorem sharpChebotarev : SharpChebotarev := by
  exact ChebStep.quantitative sharpInput pricedReciprocity

end OAI.NumberTheory.Langlands.PNT
