module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact

import OAI.NumberTheory.Langlands.FundamentalCurve.ContactProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI.GammaClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.NeedleProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveWindowCore.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveAddress.Address

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveContactDensity.proved : HaveContactDensity := by
  let := HaveRestoration.proved
  -- Same activation as ../DiagActual
  have stage : StageCore := by
    exact @StageCore.mk ActiveWindowCore.proved DiagonalAPI.proved HaveAtlas.proved
      HaveAddress.proved rankQuotients Arith.EvalRank.proved Arith.ChamberGrade.proved
      Arith.RedSpTensor.proved Arith.TangentAPI.proved FocusSlopeAPI.proved
      Arith.DeviationAPI.proof ⟨Arith.TraceKit.proved⟩ Arith.HaveCanSpec.proved
  exact @HaveContactDensity.make ⟨⟨HaveDiagActual.proved, stage,
      TowerCompletionAPI.proved, LevelSourceAPI.proved, ProductLawsAPI.proved,
      HaveContact.proved, ⟨fun _ => ⟨Tower.Needle.proved,Tower.Halo.proved⟩⟩⟩,
    ActiveAPI.proved,KernelAPI.proved,GammaAPI.proved,JetLevelAPI.proved,Arith.HaveTiltTrick.proved⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
