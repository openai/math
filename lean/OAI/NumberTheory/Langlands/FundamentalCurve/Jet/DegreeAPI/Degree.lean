module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.JetDegreeAPI.Jets
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI.Generic
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Slot
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI.Tilt

/-!
# Degree (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

public theorem DegreeAPI.proved : DegreeAPI := by
  exact @degreeAPI Bundle.haveQLoss TotalKit.proved KernelAPI.proved GenericAPI.proved
    SlotAPI.proved TiltAPI.proved JetDegreeAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
