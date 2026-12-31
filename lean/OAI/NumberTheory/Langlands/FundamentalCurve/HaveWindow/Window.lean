module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trial
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WindowAssembly
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLongWindow.Long
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.RangeAPI.RangeProof

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  RegularResolutionAPI.proved EvalRank.proved ChamberGrade.proved TowerRegularAPI.proved
  HaveLongWindow.proved SlopeTensor.proved HaveCanSpec.proved ResolutionAPI.proved_false
  BasedLifts.proved BasedTestAPI.proved TowerCompletionAPI.proved LevelCoverAPI.proved
  Watch.RangeAPI.proved

public theorem HaveWindow.proved : HaveWindow := by
  exact { trial L := L.windowLaws.1, wire L := L.windowLaws.2 }

end OAI.NumberTheory.Langlands.FundamentalCurve
