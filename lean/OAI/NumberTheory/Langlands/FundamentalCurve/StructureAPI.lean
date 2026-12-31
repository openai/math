module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Structure
import OAI.NumberTheory.Langlands.FundamentalCurve.SpectrumSpan
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLieSpectrum

/-! Closure module for `StructureAPI`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem StructureAPI.proved : StructureAPI := by
  exact @lieStructure SpectrumSpan.proved HaveLieSpectrum.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
