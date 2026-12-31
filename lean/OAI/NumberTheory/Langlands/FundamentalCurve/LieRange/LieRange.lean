module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointLieRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Forecast.Forecast
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePointCore
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestricts
import OAI.NumberTheory.Langlands.FundamentalCurve.ClearAPI.ClearAPI

/-! Closure module for `LieRange`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem LieRange.proved : LieRange := by
  have := HaveTiltTrick.proved
  have := Forecast.proved
  have := Jet.SetupAPI.proved
  have := HavePointCore.proved
  have := HaveRestricts.proved
  have := ClearAPI.proved
  exact {}

end OAI.NumberTheory.Langlands.FundamentalCurve
