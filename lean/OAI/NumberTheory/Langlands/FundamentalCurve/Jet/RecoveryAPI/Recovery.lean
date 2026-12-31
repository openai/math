module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Test
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.RecoveryProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI.Tilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

/-!
# Motion tests (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

public theorem RecoveryAPI.proved : RecoveryAPI := by
  exact @recoveryAPI TiltAPI.proved EvalRank.proved SpCylAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
