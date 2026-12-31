module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryPage

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI.Specialization
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryTape.UnaryTape

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem WindowCore.proved : WindowCore := by
  exact @WindowCore.mk HaveUnaryTape.proved LevelSourceAPI.proved KernelAPI.proved
    Arith.HaveTiltTrick.proved Jet.SpecializationAPI.proved JetLevelAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
