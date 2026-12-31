module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.ShadeGloss
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveScalarClosure.FieldAlg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

open ArithmeticIntersections

public theorem Gloss.proved : Gloss := by
  have := HaveLevelScores.proved
  have := HaveManyScalars.proved
  have := HaveScalarClosure.proved
  have := Arith.ResolutionAPI.proved_false
  exact Gloss.valid fun R => (Arith.SlopeKit.proved R).toTraceKit
