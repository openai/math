module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PowerFC
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.API
public import OAI.NumberTheory.Langlands.StepAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CurveFC.Florid
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Enforcement
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DivPull

/-! Power FC (for P3) using the Many alignment detector. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Pairing Forms HeckeLFunctions

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [(full (T := T)).CompactLaws] [Points B.k] [Points.HeightAPI B.k] [HaveOmega B.k] [RatPSD.StepAction]
    {H : Harmonic (full (T := T)).ground.K}
    {m : Metering ((full (T := T)).kit H)} {o : (full (T := T)).ground.Retained}

public theorem CurveFC.power (h : (full (T := T)).CurveFC m o)
    (many : Detection.Many (full (T := T)) m) :
    (full (T := T)).PowerFC m o := by
  let := HaveCurve.proved
  exact {
    toCurveFC := h
    divPull := T.divPull
    florid := h.florid (@curveRules _ _ _ _ (full (T := T)) inferInstance inferInstance)
    enforces := enforce_curve h.plays many
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
