module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI.Generic
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

/-! Jet level API closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem JetLevelAPI.proved : JetLevelAPI := by
  let := Arith.HaveTiltTrick.proved
  let := LevelSourceAPI.proved
  let := Jet.SetupAPI.proved
  let := Jet.GenericAPI.proved
  exact JetLevelAPI.of_lie
