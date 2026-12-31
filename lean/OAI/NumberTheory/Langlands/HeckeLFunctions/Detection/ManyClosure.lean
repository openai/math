module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.API
public import OAI.NumberTheory.Langlands.Base.Scalar
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.UnaryLaw
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FrameSurj
public import OAI.NumberTheory.Langlands.FramePull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelMetering
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.Multi
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Power
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow.Shadow
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.HeatProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.HaveApartClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePointCore
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.CriterionProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.NumberTheory.Langlands.ED.AnomalyProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECRetAPI.ECRetClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HorizontalAPI.HorizontalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Closure
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig.Radix
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureOutlook
import OAI.NumberTheory.Langlands.ED.Concentration
import OAI.NumberTheory.Langlands.ED.SkewAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.FixedAPI.FixedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSetupAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToSt
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FC
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StableSpine
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Upstream
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.NewAnchors
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameClosureLevel
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.TriggerProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaletteClosure
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Show
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.SpliceProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Wave
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Zoom
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Crown

/-!
# Detector for powers on the FC spine

Many-leg detector proof assembly. Inputs in this file come from
numerous other arguments; the conclusion here
is also intermediate, conditional on the FC spine hypotheses.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Detection

open ArithmeticIntersections

open FundamentalCurve ED Forms

-- Global inputs from upstream modules.
open Arith
attribute [local instance]
  -- Also used by Single
  HaveShadow.proved HavePricing.proved haveHeat Pairing.Overlap.haveApart
  HavePointCore.proved Axes.criterion
  -- Trigger
  HaveTiltTrick.proved Scope.Paint.palette
  ActiveAPI.proved GoodModelAPI.proved InsertionAPI.proved SecantAPI.proved
  Transverse.BaseStrongAPI.proved HasWireRealizations.proved
  -- Splice + Light
  anomalyAPI DeviationAPI.proof LimitsAPI.proved Arith.DiagonalAPI.proved
  ECRetAPI.proved NeutralEchoAPI.proved
  -- Glows
  HorizontalAPI.proved ReflectionAPI.proved HaveAtlas.proved LevelSourceAPI.proved
  -- Vault
  BasedLifts.proved BasedUniqueAPI.proved TowerCompletionAPI.proved
  FixedAPI.proof LevelSetupAPI.proof
  -- Pitch to Zoom
  Concentration.proof SkewAPI.proof HaveStrictFraming.proved
  -- Ready
  HaveWireTransition.proved

public theorem manyPower_spine {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Division] [Division.Laws] [PencilExtension.{0}]
    [HaveMotionSpectrum] [HaveHeightSpectrum]
    [Division.UnaryLaw] [Framed.FlatProductLaw] [Framed.ProductLaw]
    [Algebra K0 B.k] [B.ScalarCompat] [Points B.k] [Points.FramesAPI B.k]
    [Points.HeightAPI B.k] [Points.AccessAPI B.k] [Points.FramePull B.k] [Points.FrameSurj B.k]
    [(Tower.Level.full : T.Level).CoreScores]
    [(Tower.Level.full : T.Level).CompactLaws]
    [(Tower.Level.full : T.Level).Supply] :
    ∀ {n : ℕ}, 0 < n → (dock (Tower.Level.full : T.Level).harmonic).Power
      (Tower.Level.full : T.Level).metering n := by
  let L : T.Level := .full
  have glaze : Jet.Glaze B := fun a => (Base.ScalarCompat.compat a).symm

  -- Abstract detector mechanism
  have := Dock.trigger

  -- Establish double-jet bound
  have := Jet.splice
  have ret : B.R.DiagNRet := by
    have := B.exists_ec.choose_spec.diagRet
    exact NeutralEchoAPI.of_ret B.R
  have light : Jet.Light B.R.N := Jet.light_of_return _
  obtain ⟨A, _, _⟩ := HaveAtlas.valid T
  have glows : Jet.Glows T := Jet.show_glows A (Vertical.surface T)
    (Vertical.simultaneous T) (fun D => D.ready) glaze light
  clear ret light

  -- Approaching height vectors with families
  have := L.outlook_spine
  have sky : Jet.Vault L :=
    Jet.crown (Tower.Level.Outlook.ambient_valid (L := L)) T.heightSpectrum.toCoherentHeight L
  have := L.stock_proved
  have := Jet.booth_compatible L
  have strict : L.hScalar.StrictFraming L.scalarHom :=
    HaveStrictFraming.arith (Tower.Level.Outlook.valid (L := L))
      (L.hScalar_eq Base.ScalarCompat.compat)
  have pitch : Jet.Pitcher L := Jet.pitcher strict sky

  -- Pass to marked probes
  have := L.stable_spine
  have := L.hasToSt_spine
  have := L.running_proved
  let i : L.harmonic →ₗᵢ[ℂ] L.height := LinearIsometry.id
  have prism : Jet.Prism (L := L) L.metering i := {
    valid := L.metering_valid_spine
    skew := (T.heightSpectrum.quaternion L).choose_spec.1
    stable := Tower.Level.Stable.wireStable
    proj := L.metering_proj
  }
  have zoom : Jet.Zoom L L.metering := Jet.zoom prism glaze (L.horiz_good false) pitch

  -- Revolve => seed jets; apply detector
  have := L.gameTable
  have := L.gameLambda
  intro n
  exact manyPower (T := T) L.anchors_spine (Jet.revolve zoom glows)

public theorem many_spine {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Division] [Division.Laws] [PencilExtension.{0}]
    [HaveMotionSpectrum] [HaveHeightSpectrum]
    [Division.UnaryLaw] [Framed.FlatProductLaw] [Framed.ProductLaw]
    [Algebra K0 B.k] [B.ScalarCompat] [Points B.k] [Points.FramesAPI B.k]
    [Points.HeightAPI B.k] [Points.AccessAPI B.k] [Points.FramePull B.k] [Points.FrameSurj B.k]
    [(Tower.Level.full : T.Level).CoreScores]
    [(Tower.Level.full : T.Level).CompactLaws] :
    Many Tower.Level.full (Tower.Level.full : T.Level).metering := by
  intro n hn
  exact (manyPower_spine (T := T) hn).has

end OAI.NumberTheory.Langlands.HeckeLFunctions.Detection
