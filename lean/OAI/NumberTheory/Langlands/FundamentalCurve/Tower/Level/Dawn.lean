module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HorizonAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompactArc.CompactArc
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Dawn
import OAI.NumberTheory.Langlands.Noon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSampleAPI.Sample
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mill
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Upstream
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveGeometry.Geometry

/-! Closure for horizon propagation. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections.Arith

attribute [local instance]
  HaveDiagActual.proved
  HaveCompactArc.proved
  ProductLawsAPI.proved
  SpCylAPI.proved
  ResolutionAPI.proved_false
  TraceKit.proved
  HaveCanSpec.proved
  ChamberGrade.proved
  HaveWireTransition.proved
  HaveSpot.proved
  HaveRestoration.proved
  LevelSampleAPI.proved
  HaveAtlas.proved
  HaveMixed.proved
  HaveSpectrum.proved
  HaveExtraScores.proved
  HaveGeometry.proved
  gameLevelScores gameMill gameTable haveCylRules

theorem gameDawn
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] [(full (T := T)).CompactLaws]
    (d : (full (T := T)).FarChoices) (g : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm B.P) :
    full.denoms.Horizon (d.ultra g) := by
  let := (full (T := T)).noon (fun _ => inferInstance)
  exact Daybreak.dawn d g

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
