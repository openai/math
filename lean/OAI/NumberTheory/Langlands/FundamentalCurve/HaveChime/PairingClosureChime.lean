module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveChime.PairingChime
import OAI.NumberTheory.Langlands.FundamentalCurve.ChimeSteps
import OAI.NumberTheory.Langlands.FundamentalCurve.CarriageAPI.ClosureCarriageAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PennantLiftAPI.PennantLiftAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.ClosureRunnerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveChime.proved : HaveChime := by
  exact @haveChime CarriageAPI.proof PennantLiftAPI.proof RunnerAPI.proof
    Arith.LimitsAPI.proved Arith.DiagonalAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
