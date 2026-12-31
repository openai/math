module

public import OAI.NumberTheory.Langlands.KernelDetermination
import OAI.NumberTheory.Langlands.FundamentalCurve.Weather.KernelWise
import OAI.NumberTheory.Langlands.FundamentalCurve.Forecast.Forecast

/-! Closure module for `KernelDeterminationAPI`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem KernelDeterminationAPI.proved : KernelDeterminationAPI := by
  let := Forecast.proved
  let := @Forecast.totalKit Forecast.proved
  exact ⟨fun s firm => (Forecast.law s firm).determination⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
