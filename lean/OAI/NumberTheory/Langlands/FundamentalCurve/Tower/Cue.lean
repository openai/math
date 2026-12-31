module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Program
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Sonata
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.CastLab
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Fan
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Machine
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Solid
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToSt
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameClosureLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FC
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StableSpine
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HorizontalAPI.HorizontalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.Analysis.Langlands.Energy.GeometryAPIClosure
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureOutlook
import OAI.NumberTheory.Langlands.ED.Standard.ClosureTorsion

/-!
# Use the sonata
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Analysis.Langlands ArithmeticIntersections

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

open Phase ED Forms

open scoped ED.Standard FCScalar

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
    [B.R.TraceKit]

theorem cue_of_sonata {s : Stair T} (h : Sonata s) (k : Reach T.high.wire) :
    ∃ b, T.Intonation b ∧ Casting T b.lab ∧ b.Single := by
  have := Forms.Actual.canonicalFlatProduct
  have := Energy.geometryAPI
  have := Phase.meshes
  have := HaveWindowDepth.proved
  have := T.low.stock_proved
  have := T.high.outlook_spine
  have := T.low.outlook_spine
  have := HaveSpot.proved
  have := HaveWireTransition.proved
  have := Arith.ResolutionAPI.proved_false
  have := HorizontalAPI.proved
  have := TowerCompletionAPI.proved
  have := Arith.BasedLifts.proved
  have := Arith.BasedTestAPI.proved
  have := Phase.rolls T
  have := Phase.coherent T
  have f := h.festival k
  obtain ⟨_,p,⟨a⟩⟩ := f.1
  obtain ⟨L,c⟩ := casting T (Phase.veil T) (opening a p)
  refine ⟨L.baton T.solid, ?_, c, L.single _⟩
  intro _ _ _ _ _ _
  have := T.high.stable_spine
  have := T.high.hasToSt_spine
  have := T.high.stableHeight_spine
  have := T.low.running_proved
  exact listens T f Base.ScalarCompat.compat c _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
