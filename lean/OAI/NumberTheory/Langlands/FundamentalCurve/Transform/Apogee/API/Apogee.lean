module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.ApogeeProof
import OAI.NumberTheory.Langlands.FundamentalCurve.TransformAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI.ExtendedDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure

/-! Closure module for Apogee API. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith

public theorem API.proved : API := by
  exact @proves TransformAPI.proved KernelAPI.proved OptimizationAPI.proved Jet.ExtendedDegreeAPI.proved
    BasedLifts.proved BasedTestAPI.proved BasedUniqueAPI.proved Resolutions.proved
    TapeMap.LabelAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
