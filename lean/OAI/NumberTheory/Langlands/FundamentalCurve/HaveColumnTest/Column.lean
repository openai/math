module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb.PlumbLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveColumnTest.proved : HaveColumnTest := by
  constructor
  intro B _ _ T _ _ L
  have := HaveLevelScores.proved
  have := HaveExtraScores.proved
  have := Transverse.BaseStrongAPI.proved
  have := spot_proved B.R
  have := Arith.SlopeKit.proved B.R
  have p : Scores.Play B.model L.score := inferInstance
  exact @Shadow.Plumb.test _ _ _ _ _ _ _ _ _ p _ _ L.frame_good (Shadow.Plumb.fathom L
    (Transverse.BaseStrongAPI.strong B))
