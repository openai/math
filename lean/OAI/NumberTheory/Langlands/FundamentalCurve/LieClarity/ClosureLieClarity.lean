module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LieClarity.PointLieClarity
import OAI.NumberTheory.Langlands.FundamentalCurve.Reveille
import OAI.NumberTheory.Langlands.FundamentalCurve.LieRange.LieRange
import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.API.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.PeelClosure

/-! Closure module for `LieClarity`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem LieClarity.proved : LieClarity := by
  exact @lieClarity LieRange.proved Simulation.API.proved Simulation.Peel.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
