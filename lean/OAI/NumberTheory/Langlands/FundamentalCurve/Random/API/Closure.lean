module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Sampling

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random

public theorem API.proved : API where
  law ht hi := hi.law ht
  sampling := by
    classical
    intro T _ _ ht ι _ θ
    let : Fact (IsAddTorsion T) := ⟨ht⟩
    exact ⟨_, likely_sampling θ⟩
