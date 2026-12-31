module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.JetDegreeAPI.Jets
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI.Degree
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI.Tilt

/-!
# Extended degree (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

public theorem ExtendedDegreeAPI.proved : ExtendedDegreeAPI := by
  exact @extendedDegreeAPI Bundle.haveQLoss TotalKit.proved KernelAPI.proved
    DegreeAPI.proved TiltAPI.proved JetDegreeAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
