module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Claim
import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Conditional
import OAI.NumberTheory.Langlands.PNT.ClosureSharpChebotarev
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildFinal

/-! # Propagation closure -/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open WeightMonodromy

/-- Propagation theorem. See also `Scalar` for the manuscript's factorization. -/
theorem propagation : Claim :=
  @conditional PNT.sharpChebotarev Restr.wildRestrictionThm.basic

end OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation
