module

public import OAI.NumberTheory.Langlands.Prices
import OAI.NumberTheory.Langlands.FundamentalCurve.PricesProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup

/-! # Price formulas -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem SetupPricesAPI.proof : SetupPricesAPI := by
  let := Arith.HaveTiltTrick.proved
  let := HaveTapeTransfer.proved
  let := SlotsAPI.proved
  let := Jet.SetupAPI.proved
  exact SetupPricesAPI.of_slots

end OAI.NumberTheory.Langlands.FundamentalCurve
