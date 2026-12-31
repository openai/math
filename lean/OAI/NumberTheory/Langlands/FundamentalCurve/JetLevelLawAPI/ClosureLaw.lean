module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.LawProof
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.API.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI.Generic
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

/-! Jet level law API closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem JetLevelLawAPI.proved : JetLevelLawAPI := by
  let := Arith.HaveTiltTrick.proved
  let := LevelSourceAPI.proved
  let := Jet.SetupAPI.proved
  let := Jet.GenericAPI.proved
  let := JetLevelAPI.proved
  let := TowerCompletionAPI.proved
  let := JetLaw.API.proved
  exact JetLevelLawAPI.of_phase
