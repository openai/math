module

public import OAI.NumberTheory.Langlands.WindowModel
public import OAI.NumberTheory.Langlands.AbelRat
import OAI.NumberTheory.Langlands.LMS.SceneClosure
import OAI.NumberTheory.Langlands.Arrows.Scene.ArrowClosure

/-!
# Closure: rational subspaces
-/

namespace OAI.NumberTheory.Langlands.LMS

/-- On each grade, the whole shifted interval admits a window model,
hence (in the Q-linear case) all unconditional laws of rational subspaces. -/
public theorem exists_windowModel {C : Ac.{0}} [Tensor C] [Rows C]
    (S : LMS C) (g : Rows.Grade C) {a b : ℝ} (h : a ≤ b) :
    Nonempty (S.WindowModel g a b) := by
  let := sceneTheory
  let := Arrows.Scene.windowTheorem
  exact exists_windowModel_aux S g h

end OAI.NumberTheory.Langlands.LMS
