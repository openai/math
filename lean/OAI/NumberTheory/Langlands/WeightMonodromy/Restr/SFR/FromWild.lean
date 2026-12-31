module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Theorem
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildResult
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Average
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Enrich
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Reconstruct
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.FlagsProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Combine

/-!
# Assembly modulo WildRestrictionThm

Closure-only.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

public theorem fromWild (wild : WildRestrictionThm) :
    SimultaneousFrobeniusRestrictions :=
  combine (enrichment wild) averaging reconstruction flagsAPI

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
