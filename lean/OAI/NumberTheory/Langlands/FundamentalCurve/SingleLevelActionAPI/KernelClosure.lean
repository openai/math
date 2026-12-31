module

public import OAI.NumberTheory.Langlands.LevelActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem SingleLevelActionAPI.proved : SingleLevelActionAPI := by
  exact @singleLevelAction_of_apis Arith.HaveTiltTrick.proved HaveTapeSource.proved
    OptimizationAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
