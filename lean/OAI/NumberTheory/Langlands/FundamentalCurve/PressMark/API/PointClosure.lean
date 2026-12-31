module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.PointAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Scope
import OAI.NumberTheory.Langlands.FundamentalCurve.SpectrumSpan
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotMoverAPI

/-! Closure module for `PointAPI`, using the same package as `PointTheorems`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

attribute [local instance] SpectrumSpan.lift SpectrumSpan.unique SpectrumSpan.testKit

public theorem API.proved : API := by
  have := SpectrumSpan.proved
  have := SlotMoverAPI.proved
  exact api

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
