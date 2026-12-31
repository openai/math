module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
import OAI.NumberTheory.Langlands.FundamentalCurve.ShadeTransition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveWireTransition.proved : HaveWireTransition := by
  let := Arith.BasedLifts.proved
  let := Arith.ResolutionAPI.proved_false
  let := TowerCompletionAPI.proved
  let := LevelCoverAPI.proved
  exact haveWireTransition
