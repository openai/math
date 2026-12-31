module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Claim
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Silence
import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Rates
import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Clash

/-! # Propagation closure at the two major seams -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open WeightMonodromy

theorem conditional [PNT.SharpChebotarev] (hr : Restr.RestrictionThm) :
    Claim :=
  propagate (quiet_core hr clash)

