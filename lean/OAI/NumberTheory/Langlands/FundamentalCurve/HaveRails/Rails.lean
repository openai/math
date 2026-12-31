module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsTicket
import OAI.NumberTheory.Langlands.FundamentalCurve.Carriage.RailsAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.Routes
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePaid.Paid
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveResidual.Residual
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.RangeAPI.RangeProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.StructureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  HavePaid.proved HaveResidual.proved HaveSpectrum.proved ResolutionAPI.proved_false
  BasedTestAPI.proved BasedLifts.proved BasedUniqueAPI.proved RegularResolutionAPI.proved
  TowerRegularAPI.proved TowerCompletionAPI.proved ChamberGrade.proved EvalRank.proved
  Watch.RangeAPI.proved SlopeTensor.proved HaveCanSpec.proved StructureAPI.proved
  LevelCoverAPI.proved TransitionAPI.proved

public theorem HaveRails.proved : HaveRails := by
  exact {
    ticket := Carriage.assembleTicket
    routes hm hf := _root_.OAI.NumberTheory.Langlands.FundamentalCurve.routes hm hf
  }

end OAI.NumberTheory.Langlands.FundamentalCurve
