module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotMoverTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI.ExtendedDegree
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotJetAPI

/-! Closure module for `SlotMoverAPI`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem SlotMoverAPI.proved : SlotMoverAPI := by
  exact @slotMoverAPI BasedUniqueAPI.proved Jet.ExtendedDegreeAPI.proved SlotJetAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
