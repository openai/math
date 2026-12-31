module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Inn
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Book
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI.SampleClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.SceneAPI

/-! # Renewal closure: BookingAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith

public theorem BookingAPI.proof : BookingAPI := by
  let := DeviationAPI.proof
  let := GoodModelAPI.proved
  let := LimitSpecAPI.proved
  let := SampleAPI.proved
  let := EvalMPAPI.proved
  let := EvalRank.proved
  let := SetupPricesAPI.proof
  let := RatesAPI.proof
  let := KernelAPI.proved
  let := SceneAPI.proof
  exact BookingAPI.complete

end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
