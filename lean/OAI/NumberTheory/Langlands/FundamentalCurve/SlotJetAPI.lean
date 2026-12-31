module

public import OAI.NumberTheory.Langlands.FundamentalCurve.API
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotJetTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI.ExtendedDegree
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI

/-! Closure module for `SlotJetAPI`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem SlotJetAPI.proved : SlotJetAPI := by
  exact @slotJetAPI BasedLifts.proved BasedTestAPI.proved BasedUniqueAPI.proved
    IntervalAPI.proved KernelAPI.proved Jet.ExtendedDegreeAPI.proved SlotsAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
