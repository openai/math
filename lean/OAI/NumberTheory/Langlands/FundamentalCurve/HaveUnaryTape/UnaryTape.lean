module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryTape

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI.Generic
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryTape.UnaryTapeProof

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveUnaryTape.proved : HaveUnaryTape := by
  exact @HaveUnaryTape.make LevelSourceAPI.proved KernelAPI.proved Arith.HaveTiltTrick.proved
    Jet.GenericAPI.proved JetLevelAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
