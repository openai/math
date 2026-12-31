module

public import OAI.NumberTheory.Langlands.PointQuotient
import OAI.NumberTheory.Langlands.FundamentalCurve.RestrictsProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

/-! Closure module for `HaveRestricts`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem HaveRestricts.proved : HaveRestricts := by
  have := Resolutions.proved
  have := BasedLifts.proved
  have := BasedUniqueAPI.proved
  exact RestrictsProof.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
