module

public import OAI.NumberTheory.Langlands.Stabilizers
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PrimeAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers.Stabilizers
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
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
  HaveStabilizers.proved HaveCompact.proved HaveSpectrum.proved HaveTiltTrick.proved
  HaveCanSpec.proved EvalGapKit.proved SingleLevelActionAPI.proved SetupAPI.proved
  Jet.MotionAPI.proved

public theorem HavePrimeDistribution.proved : HavePrimeDistribution := by
  have restore {B : Base} [B.Valid] (T : Tower B) [T.Valid] : T.Restores :=
    T.restores_of_pitch (fun q => T.pitchRigidity q (T.tracksCore q))
      (T.projectsPitch T.liftsStab)
  exact { distribution T := T.primeDistribution, horizon T := T.primeHorizon }

end OAI.NumberTheory.Langlands.FundamentalCurve
