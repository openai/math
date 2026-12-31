module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Span
import OAI.NumberTheory.Langlands.FundamentalCurve.LieRange.LieRange
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure

/-! Closure module for `SpectrumSpan`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem SpectrumSpan.proved : SpectrumSpan := by
  have := LieRange.proved
  have := TowerRegularAPI.proved
  have := Resolutions.proved
  have := RegularResolutionAPI.proved
  have := BasedLifts.proved
  exact { lift := inferInstance
          unique := BasedUniqueAPI.proved
          testKit := BasedTestAPI.proved }

end OAI.NumberTheory.Langlands.FundamentalCurve
