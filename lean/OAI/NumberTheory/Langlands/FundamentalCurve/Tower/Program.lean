module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Perform
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Canonical
public import OAI.NumberTheory.Langlands.FundamentalCurve.FCScalar.Scalar
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Hymn
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Portable
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points.Reversal
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points.Audition
import OAI.NumberTheory.Langlands.Harmonic.HarmonicPull
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StandardClosureIndex
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Text
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Register

/-!
# Simultaneous comparison for the standard curve
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

open ED Forms
open scoped ED.Standard Forms.Actual

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

variable [HaveStabilizers]

/-- Additionally get an Audition (without unary pin asserted here) regardless
of elliptic scalar choice. -/
@[expose] def Recital (U : T.canvas.Scorebook) (L : T.canvas.Card) : Prop :=
  ∀ [Algebra K0 B.k], Nonempty (T.CastList U L) ∧ HaveOmega B.k

open scoped FCScalar

/-- The standard span comparisons with the same coefficient system
throughout, unary pin, and scalar flexibility for intrinsic measurements. -/
@[expose] def Program : Prop :=
  ∃ U L, T.Playbill U L ∧ T.CastOn U L ∧ T.Recital U L

omit [HaveStabilizers] in
theorem recital (b : T.canvas.Baton) (h : T.Intonation b)
    {U} (u : T.zones.Placed U) : T.Recital U b.phases.card := by
  intro β
  refine ⟨?_,haveOmega B.k⟩
  refine Actual.portable B (fun P =>
    Nonempty (P.audition U b.phases.card (Canvas.sound T.hearsFull))) ?_ ?_
  · intro α _ P _ _ _ _ _
    exact (T.performs b h u).1
  · rintro P ⟨D⟩
    have hp := @haveOmega _ _ P
    have hr := @haveOmega _ _ P.reverse
    exact ⟨P.reversePassage.reaudition D T.hearsFull.quat.J
      fun g x => (T.hearsFull.pull_J g x).symm⟩

theorem enrolled {b} (h : T.Intonation b) :
    ∃ U, T.Playbill U b.phases.card ∧ T.CastOn U b.phases.card ∧
      T.Recital U b.phases.card := by
  have := T.stamp.2.1
  obtain ⟨U,u⟩ := HasHymn.obtain_hymn (T := T)
  refine ⟨U,?_,(T.performs b h u.placed).2 u,T.recital b h u.placed⟩
  exact ⟨T.familyReading_spine,T.indexStage.deletion,u,T.registers b⟩

theorem program_of_cue (cue : ∃ b, T.Intonation b) : T.Program := by
  obtain ⟨_,h⟩ := cue
  obtain ⟨_,u⟩ := T.enrolled h
  exact ⟨_,_,u⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
