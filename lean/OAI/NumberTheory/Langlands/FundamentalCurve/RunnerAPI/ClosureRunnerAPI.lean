module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.RenewalRunnerAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerProof
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorphAPI.RunnerMorphAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure

/-! # Renewal closure: RunnerAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem RunnerAPI.proof : RunnerAPI := by
  let := RunnerMorphAPI.proof
  let := Arith.LimitsAPI.proved
  let := Arith.DiagonalAPI.proved
  let := Arith.EvalMPAPI.proved
  let := SetupPricesAPI.proof
  let := RatesAPI.proof
  exact RunnerAPI.of_transport

end OAI.NumberTheory.Langlands.FundamentalCurve
