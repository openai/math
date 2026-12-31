module

public import OAI.Probability.Langlands.WeightedSep.API
import OAI.Probability.Langlands.WeightedSep.Results
import OAI.NumberTheory.Langlands.Separation.NormalProof

/-!
# Weighted separation (closure)
-/

namespace OAI.Probability.Langlands.WeightedSep

open NumberTheory.Langlands

open Separation

universe u v

public theorem weighted : Weighted.{u,v} (fun C => Separating C) := by
  exact weighted_of_normal normalAPI.1

public theorem uniform : Uniform.{u} (fun C => Separating C) := by
  exact uniform_of_weighted weighted

end OAI.Probability.Langlands.WeightedSep
