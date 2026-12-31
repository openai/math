module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Glyph
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure

/-! Closure for canonicity on regular systems. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith

public theorem canonical {R : Arith} [R.NeutralTensor] (W : WireClass R) {U : R.wires.Sub}
    (h : U.Regular) : W.Canonical U := by
  have := RegularResolutionAPI.proved
  have := Resolutions.proved
  exact (W.body U h).canonical

end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
