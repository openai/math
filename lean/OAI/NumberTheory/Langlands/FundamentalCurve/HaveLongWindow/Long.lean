module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Long
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  HaveCompact.proved SlopeKit.proved TotalOnKit.proved HaveSpectrum.proved

public theorem HaveLongWindow.proved : HaveLongWindow := by
  exact { long L := L.longWindow_of L.structured.toEquicont }

end OAI.NumberTheory.Langlands.FundamentalCurve
