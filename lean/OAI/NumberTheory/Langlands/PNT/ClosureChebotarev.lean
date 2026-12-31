module

public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.PNT.Price
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.PNT.HeckeVP.HeckeRegion
import OAI.NumberTheory.Langlands.PNT.Disc

/-!
# Chebotarev closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

attribute [local instance] DiffEst.inputs heckePNT

theorem chebotarev : Chebotarev := by
  refine ChebStep.qualitative (fun _ _ _ _ => HeckeVP.finite_law) ?_
  intro F K _ _ _ _ _ _
  obtain ⟨P,h,-⟩ := pricedReciprocity F K
  exact ⟨P,h⟩

end OAI.NumberTheory.Langlands.PNT
