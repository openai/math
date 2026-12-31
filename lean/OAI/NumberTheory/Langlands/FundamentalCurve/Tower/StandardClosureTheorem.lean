module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Cue
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Weft
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSlot
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureOutlook
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotJetAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSampleAPI.Sample
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightClosureTowerSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightClosureHeightSlot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMeshClosure
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer

/-!
# The standard program
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

open Phase ED
open ArithmeticIntersections Arith Forms

open scoped ED.Standard Forms.Actual

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

theorem recital_iff (U : T.canvas.Scorebook) (L : T.canvas.Card) :
    T.Recital U L ↔ ∀ [Algebra K0 B.k], Nonempty (T.CastList U L) ∧ HaveOmega B.k :=
  Iff.rfl

open scoped FCScalar

theorem castOn_iff (U : T.canvas.Scorebook) (L : T.canvas.Card) :
    T.CastOn U L ↔ ∃ D : T.CastList U L, ∃ E : D.Unmasked,
      ∀ o, ∃ s : T.high.StackFC T.high.metering o, E.Pinned s.solo.forms :=
  Iff.rfl

variable [HaveStabilizers]

theorem program_iff : T.Program ↔
    ∃ U L, T.Playbill U L ∧ T.CastOn U L ∧ T.Recital U L :=
  Iff.rfl

omit [HaveStabilizers] in
theorem exists_intonation :
    ∃ b, T.Intonation b ∧ Casting T b.lab ∧ b.Single := by
  have := enoughLocal
  have := HaveTiltTrick.proved
  have := ResolutionAPI.proved_false
  have := BasedLifts.proved
  have := BasedUniqueAPI.proved
  have := TowerCompletionAPI.proved
  have := HaveAtlas.proved
  have := LevelSampleAPI.proved
  have := IntervalAPI.proved
  have := TraceKit.proved B.R
  have := JetLevelAPI.proved
  have := SlotJetAPI.proved
  have := heightAPI
  have := heightSlotAPI
  have := modesTheory.{0}
  have := HaveTapeTransfer.proved
  have := haveMesh
  have : Means := ⟨fun p V _ w => ⟨p.mean_integrable V w,p.mean_apply V w⟩⟩
  have := T.high.outlook_spine
  obtain ⟨A,_,_⟩ := HaveAtlas.valid T
  have a := A.isTape
  have r : LoomReady A := by
    refine ⟨a.forSlots,T.high.sample_D,a.horizontal _ (by simp),a.allSlots _ (by simp),
      (A.horizontal T.low false (by simp)).toValid,fun b fit w => ?_⟩
    rw [← b.profile fit]
    exact A.slot_pull T.low.le_full ((A.forSlots T.low).slots.ambient.valid.ok_box (b.box fit) w)
      false (by simp)
  obtain ⟨s,h⟩ := perform A r T.heightSetup_proved
  exact T.cue_of_sonata h (reach_level _)

/-- Simultaneous standard comparison.
Use with `scene` (CanPresent supplies all extra arguments to form
`T.canvas`, convention freely chosen), `loud`, and
`HaveStabilizers.proved`. -/
theorem program : T.Program := by
  exact T.program_of_cue (T.exists_intonation.imp fun _ => And.left)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
