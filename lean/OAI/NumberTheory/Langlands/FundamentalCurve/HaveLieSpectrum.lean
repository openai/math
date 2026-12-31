module

public import OAI.NumberTheory.Langlands.TowerSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.LieRange.LieRange
import OAI.NumberTheory.Langlands.FundamentalCurve.LieClarity.ClosureLieClarity
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure

/-! Closure module for `HaveLieSpectrum`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem HaveLieSpectrum.proved : HaveLieSpectrum := by
  exact @lieSpectrum LieRange.proved LieClarity.proved TransitionAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
