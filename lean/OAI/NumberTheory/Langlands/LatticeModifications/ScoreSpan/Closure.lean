module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent

import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.BT.CAT

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
open scoped Ac

open ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

theorem shadows (W : Palace S) [W.Excellent] : Stack.Shadows W.toAtrium := by
  let := haveTrajectory
  let := Campus.Close.feedbackKit
  exact proof W S.okLie fun _ _ l ↦ ⟨HaveKinematics.laws l, l.heights⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
