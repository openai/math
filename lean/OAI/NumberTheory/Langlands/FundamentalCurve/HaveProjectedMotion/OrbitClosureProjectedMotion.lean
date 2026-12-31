module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveProjectedMotion.OrbitsProjectedMotion
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Proj.ProjectedAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalGapKit
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.BaseAmbient

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet

attribute [local instance]
  HaveRestoration.proved HaveSpectrum.proved HaveTiltTrick.proved HaveCanSpec.proved
  EvalGapKit.proved SingleLevelActionAPI.proved SetupAPI.proved Jet.MotionAPI.proved

public theorem HaveProjectedMotion.proved : HaveProjectedMotion := by
  exact { retained h hm _ hp e _ hz := h.retainedAux hm hp e hz
          good h hm _ _ _ hl hf _ hp hg := h.goodAux hm hl hf hp hg }

end OAI.NumberTheory.Langlands.FundamentalCurve
