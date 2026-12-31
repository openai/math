module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
import OAI.NumberTheory.Langlands.FundamentalCurve.Pure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelWaveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.DiffusionClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem havePureJump : HavePureJump := by
  have h : DiffusionTheory := diffusionTheory
  exact @havePureJump_of haveLevelWave h Arith.HaveTiltTrick.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
