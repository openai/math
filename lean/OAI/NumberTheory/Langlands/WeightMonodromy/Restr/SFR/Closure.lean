module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Theorem
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.FromWild
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildFinal

/-!
# Simultaneous Frobenius restrictions

Closure only.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

public theorem simultaneousFrobeniusRestrictions :
    SimultaneousFrobeniusRestrictions := by
  exact fromWild wildRestrictionThm

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
