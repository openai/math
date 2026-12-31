module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveConj.WaveConj
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PrimeAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.LieOrbitAPI.LieOrbit
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLieSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.PrelimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalGapKit
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.BaseAmbient

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet Tower Level

attribute [local instance]
  LieOrbitAPI.proved EvalPointKit.proved SlopeTensor.proved TotalOnKit.proved
  HaveLieSpectrum.proved prelimTheory HaveTiltTrick.proved HaveCanSpec.proved EvalGapKit.proved
  SingleLevelActionAPI.proved SetupAPI.proved Jet.MotionAPI.proved

public theorem HaveConj.proved : HaveConj := by
  constructor
  intro B _ T _ q
  have h := LieOrbitAPI.lie (Valid.level q)
  have := (lie q).compactLaws_of h.calibrated h.toCompactPrinciple B.prelim.coprime h.wandering
  exact T.eventual_conj q (T.pitchRigidity q (T.tracksCore q))

end OAI.NumberTheory.Langlands.FundamentalCurve
