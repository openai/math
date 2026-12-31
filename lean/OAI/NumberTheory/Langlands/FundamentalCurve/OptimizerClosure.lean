module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CriterionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOptimizerAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveBid
import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryBid
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelAttainmentAPI.LevelAttainmentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI.PenaltyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem CriterionAPI.proved : CriterionAPI := by
  let := HaveTiltTrick.proved
  let := FocusSlopeAPI.proved
  let := DeviationAPI.proof
  let := ChargeTensorAPI.proved
  let := ActiveTapeAPI.proved
  exact activeOptimizer

theorem UnaryOptimizerAPI.proved : UnaryOptimizerAPI := by
  let := HaveTiltTrick.proved
  let := FocusSlopeAPI.proved
  let := DeviationAPI.proof
  let := ChargeTensorAPI.proved
  let := ActiveTapeAPI.proved
  let := KernelAPI.proved
  let := OptimizationAPI.proved
  let := LevelAttainmentAPI.proved
  let := TowerCompletionAPI.proved
  let := PenaltyAPI.proved
  exact unaryOptimizer

end OAI.NumberTheory.Langlands.FundamentalCurve
