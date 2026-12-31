module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.RecoveryAPI.Recovery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI.Specialization

/-!
# Core motion (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

public theorem MotionAPI.proved : MotionAPI := by
  exact @motionAPI EvalRank.proved SpCylAPI.proved RecoveryAPI.proved
    KernelAPI.proved SpecializationAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
