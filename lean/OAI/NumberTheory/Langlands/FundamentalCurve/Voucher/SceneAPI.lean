module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Scene
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.SceneProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.WallUIProof
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth

/-! # Renewal closure: SceneAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith

public theorem SceneAPI.proof : SceneAPI := by
  let := PNT.primeTheorem
  let := HaveTapeTransfer.proved
  let := modesTheory.{0}
  let := LimitsAPI.proved
  let := DiagonalAPI.proved
  let := LimitSpecAPI.proved
  let := GoodModelAPI.proved
  let := HaveTapeDepth.proved
  let := WallUI.complete
  exact SceneAPI.complete

end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
