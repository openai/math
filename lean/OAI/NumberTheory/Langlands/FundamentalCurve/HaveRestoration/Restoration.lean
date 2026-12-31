module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PrimeAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePrimeDistribution.Prime
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalGapKit
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.BaseAmbient

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet

attribute [local instance]
  HavePrimeDistribution.proved HaveCompact.proved HaveSpectrum.proved HaveTiltTrick.proved
  HaveCanSpec.proved EvalGapKit.proved SingleLevelActionAPI.proved SetupAPI.proved
  Jet.MotionAPI.proved HaveAtlas.proved

public theorem HaveRestoration.proved : HaveRestoration := by
  exact { restoresPhase T := T.restoresPhase_of_atlas (fun q => T.tracksCore q) T.liftsStab }

end OAI.NumberTheory.Langlands.FundamentalCurve
