module

public import OAI.NumberTheory.Langlands.TowerSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.LimitAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLieSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ClearAPI.ClearAPI

/-! Closure module for `HaveSpectrum`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem HaveSpectrum.proved : HaveSpectrum := by
  exact @haveSpectrum HaveLieSpectrum.proved TowerCompletionAPI.proved LevelCoverAPI.proved
    TowerRegularAPI.proved Resolutions.proved RegularResolutionAPI.proved
    BasedTestAPI.proved BasedLifts.proved IntervalAPI.proved ClearAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
