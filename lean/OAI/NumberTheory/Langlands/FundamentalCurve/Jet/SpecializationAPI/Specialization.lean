module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI.Degree

/-!
# Specialization (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

public theorem SpecializationAPI.proved : SpecializationAPI := by
  exact @specializationAPI Bundle.haveQLoss TotalKit.proved KernelAPI.proved DegreeAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
