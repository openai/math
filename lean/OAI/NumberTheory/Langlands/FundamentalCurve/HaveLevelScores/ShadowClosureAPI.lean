module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungCore
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelAttainmentAPI.LevelAttainmentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScalesClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.ConsoleClose

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveLevelScores.proved : HaveLevelScores := by
  constructor
  intro B _ _ T _ _ L
  have := HaveSpectrum.proved
  have := HaveCompact.proved
  have := EvalPointKit.proved B.R
  have := Arith.SlopeKit.proved B.R
  have := spot_proved B.R
  have := Arith.HaveTiltTrick.proved
  have : B.R.FormScales := Arith.formScales
  have := Arith.ResolutionAPI.proved_false
  have := LevelCoverAPI.proved
  have := LevelAttainmentAPI.proved
  have := TowerCompletionAPI.proved
  have := HaveWireTransition.proved
  have := Shadow.haveConsole
  have := L.attained
  exact Shadow.Rung.core L L.continuous L.scales L.structured
