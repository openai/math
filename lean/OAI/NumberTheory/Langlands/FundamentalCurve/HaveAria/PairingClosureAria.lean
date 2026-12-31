module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveAria.PairingAria
import OAI.NumberTheory.Langlands.FundamentalCurve.AriaSteps
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveResidual.Residual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveAria.proved : HaveAria := by
  exact @haveAria Jet.SetupAPI.proved SlotsAPI.proved HaveTapeDepth.proved
    SetupPricesAPI.proof RatesAPI.proof HaveSpot.proved HaveWindowDepth.proved
    HaveResidual.proved Arith.TotalKit.proved Arith.TraceKit.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
