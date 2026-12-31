module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Towline.Fast.Claim
import OAI.NumberTheory.Langlands.GaloisReciprocity.Towline.Moored
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildFinal
import OAI.NumberTheory.Langlands.PNT.ClosureSharpChebotarev

/-!
# Tail closure
-/

noncomputable section


namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Towline

open WeightMonodromy

open Real _root_.Filter _root_.NumberField

public theorem fast : Fast := by
  exact @moored PNT.sharpChebotarev Restr.wildRestrictionThm.basic

end OAI.NumberTheory.Langlands.GaloisReciprocity.Towline
