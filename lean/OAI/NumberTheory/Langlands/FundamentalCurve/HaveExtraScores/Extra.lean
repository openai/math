module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.Lessee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLongWindow.Long
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveExtraScores.proved : HaveExtraScores := by
  constructor
  intro B _ _ T _ _ L
  have := HaveSpectrum.proved
  have := HaveCompact.proved
  have := EvalPointKit.proved B.R
  have := Arith.SlopeKit.proved B.R
  have := spot_proved B.R
  have := HaveLongWindow.proved
  have := BaseDescentAPI.proved
  have := Arith.descentAPI
  have := HaveLevelScores.proved
  have := Shadow.Rung.stations L L.structured
  exact Shadow.Rung.extra L (HaveCompact.weight B) (Arith.DescentAPI.cuts B.descentScope)
