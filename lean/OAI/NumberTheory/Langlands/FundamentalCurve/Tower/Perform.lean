module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Intonation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Playbill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Pin
public import OAI.ArithmeticGeometry.Langlands.FundamentalCurve.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductForms
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Pinned
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GenStableKit
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureUnary
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FC
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToSt
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosurePinching
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StableSpine
import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Proof
import OAI.NumberTheory.Langlands.StepProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Setting
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Solid
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition

/-!
# Harmonic comparison on the standard span, calibrated at the left node
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

open ED Forms Canvas

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
variable [Division] [HaveHeightSpectrum] [Algebra K0 B.k]
    [Points B.k] [Points.FramesAPI B.k]

/-- A harmonic comparison on the whole span, agreeing on the left
with unary FC forms. -/
@[expose] def CastOn (U : T.canvas.Scorebook) (L : T.canvas.Card) : Prop :=
  ∃ D : T.CastList U L, ∃ E : D.Unmasked,
    ∀ o, ∃ s : T.high.StackFC T.high.metering o, E.Pinned s.solo.forms

variable [Division.Laws] [PencilExtension.{0}] [HaveMotionSpectrum]
    [Division.UnaryLaw] [Framed.FlatProductLaw] [Framed.ProductLaw] [B.ScalarCompat]
    [Points.HeightAPI B.k] [Points.AccessAPI B.k] [Points.FramePull B.k] [Points.FrameSurj B.k]

set_option backward.isDefEq.respectTransparency.types false in
theorem performs (b : T.canvas.Baton) (h : T.Intonation b)
    {U} (placed : T.zones.Placed U) :
    Nonempty (T.CastList U b.phases.card) ∧
    (T.Hymn U → T.CastOn U b.phases.card) := by
  have := HaveManyScalars.proved
  have := RatPSD.stepAction
  have := Global.recovery
  have := haveOmega B.k
  have := havePinching B.k
  have := HaveWireTransition.proved
  have := T.high.stable_spine
  have := T.high.hasToSt_spine
  have := T.high.stableHeight_spine
  let e := T.high.stableEquiv
  have : T.canvas.high.HasSt T.canvas.d := Level.Stable.hasSt (L := T.high)
  have : T.canvas.D.sc.HasStPull := Level.Stable.hasStPull (L := T.high)
  have dense : T.canvas.LeftDense := T.high.dense_stableUnary T.high.harmonic
  obtain ⟨D,E,pin⟩ := setting (b := b) (H := T.hearsFull) (p := sound T.hearsFull)
    T.amplified placed dense h e fun z x =>
      (T.high.unStable_pull z x).trans (T.high.harmonic_pull z _).symm
  refine ⟨⟨D⟩,fun u => ?_⟩
  refine ⟨D,E, fun o => ?_⟩
  have s := T.high.stackFC_spine o
  refine ⟨s,pin _ _ (u.left o) ?_⟩
  intro hw _ hf r x
  let X := T.high.xDesk T.high.harmonic o
  have : (T.high.xDesk T.high.harmonic o).Working := hw
  have : (T.high.xDesk T.high.harmonic o).meter.HasSt X.D :=
    inferInstanceAs (T.canvas.high.HasSt T.canvas.d)
  have y := s.forms_log (i := e) (fun _ _ _ => rfl) r hf (e x)
  rwa [LinearIsometryEquiv.symm_apply_apply] at y

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
