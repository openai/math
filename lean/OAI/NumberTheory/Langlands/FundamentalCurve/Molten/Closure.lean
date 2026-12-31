module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Theorem
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Assembly
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRow.Row
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Jet Arith

public theorem proved : Theorem := by
  exact @assembly SetupAPI.proved MotionAPI.proved KernelAPI.proved.toCoreAPI
    SpCylAPI.proved EvalRank.proved rankQuotients HaveTapeRow.proved
    HaveTapeTransfer.proved HaveTapeRank.proved modesTheory waveTheory
    (fun _ => inferInstance)

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
