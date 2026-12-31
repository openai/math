module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tocsin.Alarm
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Rote
import OAI.NumberTheory.Langlands.LatticeModifications.Tocsin.Seat
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.Logic.Langlands.Deliver
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.CategoryTheory.Langlands.ZoomProof

/-!
# Activation
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tocsin

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]

theorem Alarm.proved (W : Palace S) [W.Practiced] : Alarm W := by
  let := zoomKit
  exact Alarm.fromPractice W

end OAI.NumberTheory.Langlands.LatticeModifications.Tocsin
