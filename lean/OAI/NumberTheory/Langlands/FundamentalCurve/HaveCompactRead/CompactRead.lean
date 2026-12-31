module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactRead

import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindow.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalGapKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactReadProof

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveCompactRead.proved : HaveCompactRead := by
  exact @HaveCompactRead.make HaveSpectrum.proved Arith.HaveCanSpec.proved EvalGapKit.proved
    HaveWindow.proved LevelSourceAPI.proved Arith.TangentAPI.proved rankQuotients
    Arith.EvalRank.proved Arith.RedSpTensor.proved Arith.ChamberGrade.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
