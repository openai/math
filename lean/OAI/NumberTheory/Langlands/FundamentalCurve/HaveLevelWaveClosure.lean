module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.FundamentalCurve.WaveTransition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem haveLevelWave : HaveLevelWave := by
  exact @haveLevelWave_of HaveTapeTransfer.proved Arith.HaveTiltTrick.proved
    modesTheory waveTheory

end OAI.NumberTheory.Langlands.FundamentalCurve
