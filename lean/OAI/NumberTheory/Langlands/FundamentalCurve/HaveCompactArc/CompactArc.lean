module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactArc

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompactRead.CompactRead
import OAI.NumberTheory.Langlands.FundamentalCurve.WindowCore.WindowClosureCore

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveCompactArc.proved : HaveCompactArc := by
  exact @HaveCompactArc.make HaveCompactRead.proved HaveMixed.proved WindowCore.proved
    Arith.HaveCanSpec.proved FocusSlopeAPI.proved Arith.DeviationAPI.proof
    Arith.ChamberGrade.proved Arith.EvalRank.proved Arith.RedSpTensor.proved
    TowerCompletionAPI.proved LevelCoverAPI.proved OptimizationAPI.proved
    Arith.TraceKit.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
