module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual

import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelLawAPI.ClosureLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSampleAPI.Sample
import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ActualConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveWindowCore.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveAddress.Address
import OAI.NumberTheory.Langlands.FundamentalCurve.WindowClosureAxisUnary
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Film.Positive
import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Shutter.ShutterH

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveDiagActual.proved : HaveDiagActual := by
  have sector : HaveSectorMean := by
    let := HaveVertical.proved
    constructor
    intro _ B _ _ T _ _ J _ y i X P A _ _ w α β h v V s hw hh sub hs t
    obtain ⟨D, hd⟩ := (Vertical.surface T).1
    have sc := hd.scene y .full .loss
    obtain ⟨_, wit⟩ := sc.witness P.d
    obtain ⟨_, hc⟩ := Vertical.surfaceH T A D hd y .full
    exact AJ.Film.positive h v hh sc.good wit (AJ.Shutter.receives sc.good hc) hw sub hs t
  have stage : StageCore := by
    exact @StageCore.mk ActiveWindowCore.proved DiagonalAPI.proved HaveAtlas.proved
      HaveAddress.proved rankQuotients Arith.EvalRank.proved Arith.ChamberGrade.proved
      Arith.RedSpTensor.proved Arith.TangentAPI.proved FocusSlopeAPI.proved
      Arith.DeviationAPI.proof ⟨Arith.TraceKit.proved⟩ Arith.HaveCanSpec.proved
  have survey : SurveyCore := by
    let := GermExactAPI.proved
    exact @SurveyCore.mk stage ⟨Arith.SlopeTensor.proved⟩ inferInstance
      JetLevelLawAPI.proved LevelSampleAPI.proved TowerCompletionAPI.proved sector
  exact @HaveDiagActual.make survey ⟨fun _ => inferInstance⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
