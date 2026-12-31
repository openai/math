module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowField
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin.TwinArithmetic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin.TwinMeter
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveScalarClosure.proved : HaveScalarClosure := by
  have := Shadow.Twin.MeterBridge.proved
  have := Arith.clearSplitAPI
  have := BaseDescentAPI.proved
  exact ⟨fun B _ => Shadow.Twin.closed _ B.descentScope⟩
