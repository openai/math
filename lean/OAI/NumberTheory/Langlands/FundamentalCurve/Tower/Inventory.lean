module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StandardClosureTheorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Repertory
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FormsStableHeight
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Fuse
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GenStableKit
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToSt
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FC
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosurePinching
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StableSpine
import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Proof
import OAI.NumberTheory.Langlands.StepProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Solid
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion

/-!
# A simultaneous inventory on finite words
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

open ED Forms Canvas

open scoped ED.Standard Forms.Actual FCScalar

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
    [HaveStabilizers]

/-- Supplement: the single-finite-word representatives proposition
(fc:standard:span), simultaneously with program. -/
theorem inventory :
    ∃ (b : T.canvas.Baton) (U : T.canvas.Scorebook),
      T.Playbill U b.phases.card ∧ T.CastOn U b.phases.card ∧
      T.Recital U b.phases.card ∧ T.Intonation b ∧ Phase.Casting T b.lab ∧ b.Single ∧
      ∃ (_ : RatPSD.StepAction) (_ : HaveOmega B.k)
        (_ : T.high.Stable) (_ : T.high.HasToSt) (_ : T.high.StableHeight)
        (_ : T.canvas.high.HasSt T.canvas.d) (_ : ∀ i, (T.zones.desk U i).Working) (a : _),
        Repertory T.zones U a (sound T.hearsFull) T.high.stableEquiv b := by
  obtain ⟨b,h,cast,one⟩ := T.exists_intonation
  obtain ⟨U,u,c,d⟩ := T.enrolled h
  have := HaveManyScalars.proved
  have := RatPSD.stepAction
  have := Global.recovery
  have := haveOmega B.k
  have := havePinching B.k
  have := HaveWireTransition.proved
  have := T.high.stable_spine
  have := T.high.hasToSt_spine
  have := T.high.stableHeight_spine
  have : T.canvas.high.HasSt T.canvas.d := Level.Stable.hasSt (L := T.high)
  have : T.canvas.D.sc.HasStPull := Level.Stable.hasStPull (L := T.high)
  have dense : T.canvas.LeftDense := T.high.dense_stableUnary T.high.harmonic
  have := haveComponent B.k
  have := clockRead B.k
  obtain ⟨w,r⟩ := repertory T.zones U T.amplified (sound T.hearsFull) T.high.stableEquiv
    Desk.holds_words (B := b) u.book.placed dense h (fun z x =>
      (T.high.unStable_pull z x).trans (T.high.harmonic_pull z _).symm)
  exact ⟨b,U,u,c,d,h,cast,one,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,w,_,r⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
