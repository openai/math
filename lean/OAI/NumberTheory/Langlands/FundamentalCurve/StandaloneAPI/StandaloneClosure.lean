module

public import OAI.NumberTheory.Langlands.FundamentalCurve.StandaloneAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.StandaloneAPI.StandaloneVerify
import OAI.NumberTheory.Langlands.FundamentalCurve.OpticAPI.OpticClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.OptimizerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI.PenaltyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source

/-! Endpoint of the standalone dimension formula. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem StandaloneAPI.proved : StandaloneAPI := by
  exact @StandaloneAPI.verify HaveTiltTrick.proved KernelAPI.proved LevelSourceAPI.proved
    PenaltyAPI.proved OpticAPI.proved UnaryOptimizerAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
