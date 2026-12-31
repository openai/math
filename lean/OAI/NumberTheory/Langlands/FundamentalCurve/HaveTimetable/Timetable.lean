module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Schedule
import OAI.NumberTheory.Langlands.FundamentalCurve.Timetable
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRails.Rails
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveEscape.Escape
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  HaveRails.proved HaveCompact.proved HaveEscape.proved HaveSpectrum.proved LevelCoverAPI.proved
  TowerCompletionAPI.proved TransitionAPI.proved PNT.primeTheorem SlopeTensor.proved
  ResolutionAPI.proved_false BasedLifts.proved BasedUniqueAPI.proved

public theorem HaveTimetable.proved : HaveTimetable := by
  exact { timetable T := assembleTimetable T }

end OAI.NumberTheory.Langlands.FundamentalCurve
