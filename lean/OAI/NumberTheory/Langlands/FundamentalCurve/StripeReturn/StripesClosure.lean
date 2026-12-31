module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Stripes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
import OAI.NumberTheory.Langlands.FundamentalCurve.StripeReturn.StripesReturn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve.StripeReturn

open ArithmeticIntersections Arith

public theorem of_ec {R : Arith} {Λ} (h : EC R Λ) : StripeReturn R := by
  let := LimitsAPI.proved
  let := DiagonalAPI.proved
  exact of_loop h

end OAI.NumberTheory.Langlands.FundamentalCurve.StripeReturn
