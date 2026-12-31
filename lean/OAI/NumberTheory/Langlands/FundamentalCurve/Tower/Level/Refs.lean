module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Reference
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelMetering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileDegree
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.ED.Division.UnaryLaw
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.Base.Scalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
public import OAI.NumberTheory.Langlands.FramePull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FrameSurj

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FC
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StableSpine
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToSt
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DivPull
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignClosureFactory
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mirror
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.CylClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Upstream
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageClosureBench
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Reprise
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageClosureGala
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Curtain

/-!
# Closure of reference comparisons
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms

public theorem refs_spine
    {B : Base} [B.R.NeutralTensor] [B.Valid]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    [Division] [Division.Laws] [PencilExtension.{0}]
    [HaveMotionSpectrum] [HaveHeightSpectrum]
    [Division.UnaryLaw] [Framed.FlatProductLaw] [Framed.ProductLaw]
    [Algebra K0 B.k] [B.ScalarCompat] [Points B.k] [Points.FramesAPI B.k]
    [Points.HeightAPI B.k] [Points.AccessAPI B.k] [Points.FramePull B.k] [Points.FrameSurj B.k]
    [(full : T.Level).CoreScores] [(full : T.Level).CompactLaws] :
    (full : T.Level).metering.Refs (full : T.Level).divDeg := by
  let L := (full : T.Level)
  let := HaveCurve.proved
  let := HaveUnaryGates.proved
  let := haveCylRules
  let := HaveSpot.proved
  let := HaveWindowDepth.proved
  let := L.running_proved
  let := L.benchKit_proved
  let := gameRich (T := T)
  let := L.gameCompactifies
  let := T.divPull
  let := L.outlook_spine
  let := gala_spine T
  let := L.stable_spine
  let := L.hasToSt_spine
  have v := L.metering_valid_spine
  have h : Facing L.metering L.seat := facing_of_projection
    Stable.wireStable v L.metering_perp L.metering_proj
  exact curtain v (factory_proved (Base.ScalarCompat.compat (B := B)) v L.metering_perp)
    (reprise h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
