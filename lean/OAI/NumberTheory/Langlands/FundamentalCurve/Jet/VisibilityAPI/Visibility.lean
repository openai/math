module

public import OAI.NumberTheory.Langlands.SeedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.VisibilityProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI.Specialization
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.RecoveryAPI.Recovery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure

/-!
# Visibility (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

public theorem VisibilityAPI.proved : VisibilityAPI := by
  exact @visibilityAPI HaveTiltTrick.proved scalarLevelAPI KernelAPI.proved SetupAPI.proved
    SpecializationAPI.proved RecoveryAPI.proved EvalRank.proved SpCylAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
