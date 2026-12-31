module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointStatement
import OAI.NumberTheory.Langlands.FundamentalCurve.SpectrumSpan
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure

/-! Closure module for `PointTheorems`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem PointTheorems.proved : PointTheorems := by
  exact @pointTheorems SpectrumSpan.proved HaveSpectrum.proved TowerCompletionAPI.proved
    LevelCoverAPI.proved TowerRegularAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
