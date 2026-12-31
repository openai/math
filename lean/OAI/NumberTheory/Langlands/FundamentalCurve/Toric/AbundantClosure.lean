module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Abundant
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AbundantProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.RawClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Aligned
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PricesProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExtractFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.OC.WireClosure
import OAI.NumberTheory.Langlands.OC.RankClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ClosureGauge

/-!
# Abundance closure
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections

theorem abundance : Abundance := by
  let := Arith.HaveCanSpec.proved
  let := OC.wireAPI
  let := OC.rankAPI
  let := rawAPI
  let := Comp.twistAPI
  let := axesFull
  let := pricesProof
  let := landingProof
  apply abundantProof
  intro B _ w H G _ S h ok c L K a b
  exact h.unique ok c a b

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
