module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MillAPI
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Upstream
import OAI.NumberTheory.Langlands.FundamentalCurve.GeoFeeds
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill.Outcome
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Inputs
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

/-! Closure, comparison outcomes. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Mill ArithmeticIntersections.Arith

attribute [local instance]
  gameLevelScores gameLevelContact LevelSourceAPI.proved
  EvalRank.proved HaveCanSpec.proved ChamberGrade.proved
  HaveSpot.proved TraceKit.proved HaveSpectrum.proved

theorem gameMill {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.MillLaws := by
  have good (v) : (B.compact v).canSpec.Good := inferInstance
  exact millLaws good L.gameShift
    (compact_of_lens good (fun _ => HaveLevelContact.ratContact B _) L.hasLens)
    (wanderingInvoice (fun N => N.structured.toWspLaws) L.gameProjects)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
