module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Provision
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MapClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LightClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailXClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.SupperClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.GauzeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.WinningsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.DayRadio
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.AxisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.KitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Closure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open _root_.Filter ArithmeticIntersections Arith Anchor
open scoped AG.Concrete Concrete

section
variable [DayKit]

theorem anchorsDay : ∀ᶠ t in Day.daytime, (∀ i, 0 < t.S.clock.dim i) →
    Show t.W.toAtrium t.d := by
  filter_upwards [Day.recovery, Day.light, Day.mailX, Day.supper]
    with t recovery light mail supper
  intro pos p hp l
  apply deliver _ _ (recovery pos p hp l)
  have rig := t.W.rigorous p
  have sweep : Fleet.SweepLaw.{0} (t.W.fleet p) := t.W.sweep p
  let μ := roster t.W.toAtrium p
  have meal : Meal μ l := by
    intro I U _ y r A slots _ v season e
    have m := supper p hp l (D := fun i => (μ (e i)).D) v season
      (fun i => (μ (e i)).has)
    exact ⟨m.1, m.2.2 slots⟩
  let := haveTrajectory
  have quiet : QuietLaw μ l t.d := by
    intro I U _ y r A k a j single morn e
    exact Point.Beacon.quiet t.S.okLie (light _ _ (.mk p e hp l)) (mail _ _ (.mk p e hp l))
      r A U a j single morn
  exact spark meal (Closure.winnings rig sweep t.hd hp l)
    (lease meal (ScoreSpan.shadows t.W p hp l) quiet)
    (fun q _ => (FieldSetup.Scope.Quake.axisAPI q).toAhead)
    (rig.radio sweep l) (fun x => l.dayK_isCO x)

end

/-- Choose arithmetic. -/
theorem anchors {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
    (hd : 0 < S.clock.totalDim) (pos : ∀ i, 0 < S.clock.dim i) :
    ∃ (_kit : DayKit) (W : Palace S) (_ex : W.Excellent) (d : Daylight S),
      Show W.toAtrium d := by
  obtain ⟨kit⟩ := dayKit_exists
  obtain ⟨W, ex, r, d, h⟩ := Day.arrive_any anchorsDay S hd
  exact ⟨kit, W, ex, d, h pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
