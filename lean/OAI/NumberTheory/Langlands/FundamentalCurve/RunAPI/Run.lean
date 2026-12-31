module

public import OAI.NumberTheory.Langlands.RunAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSetupAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure

/-! Closure: RunAPI. -/

open OAI.NumberTheory.Langlands FundamentalCurve

attribute [local instance]
  LevelSetupAPI.proof
  BaseFormCompleteAPI.proved

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem RunAPI.proved :
    RunAPI := by
  constructor
  intro G _ _ _ _ _ B _ m hm
  have := B.formComplete
  exact hm.exists_runSetup_of_full

end OAI.NumberTheory.Langlands.FundamentalCurve
