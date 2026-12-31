module

public import OAI.Probability.Langlands.Amal.AmalgamationAPI.Amalgamation
import OAI.Probability.Langlands.Amal.Synthesis
import OAI.Logic.Langlands.Deliver
import OAI.NumberTheory.Langlands.Transverse.Closure
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.Law.AttainClosure
import OAI.NumberTheory.Langlands.Law.TreeClosure
import OAI.Probability.Langlands.BridgeClosure
import OAI.Probability.Langlands.Amal.TensorLawAPI.LawClosure

/-!
# Amalgamation: closure
-/

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

attribute [local instance] Transverse.finiteAPI Transverse.approxAPI

public instance amalgamationAPI : AmalgamationAPI := by
  exact synthesis

end OAI.Probability.Langlands.Amal
