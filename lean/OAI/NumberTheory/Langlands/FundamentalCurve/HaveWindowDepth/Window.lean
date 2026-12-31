module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial.DialWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveWindowDepth.proved : HaveWindowDepth := by
  constructor
  intro B _ _ T _ L
  have := HaveSpectrum.proved
  have := HaveCompact.proved
  have := EvalPointKit.proved B.R
  have := Arith.SlopeKit.proved B.R
  have := spot_proved B.R
  have := Arith.ResolutionAPI.proved_false
  exact Shadow.Dial.window L.structured.acts
