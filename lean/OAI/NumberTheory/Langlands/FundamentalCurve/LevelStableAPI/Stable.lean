module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelStableAPI.StableAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.StableProof
import OAI.CategoryTheory.Langlands.WitnessClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure

/-! Closure: `LevelStableAPI`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

public theorem LevelStableAPI.proved : LevelStableAPI := by
  exact @levelStableAPI witnessAPI Transverse.BaseStrongAPI.proved
    Transverse.BaseTailsAPI.proved TowerCompletionAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
