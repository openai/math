module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpot
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.Serre.AbelClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem spot_proved (R : Arith) : R.Spot := by
  have := EvalPointKit.proved R
  have := Arith.SlopeKit.proved R
  exact Shadow.Step.spot

public theorem HaveSpot.proved : HaveSpot := by
  exact ⟨fun _ _ => spot_proved _⟩
