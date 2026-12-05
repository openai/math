module

public import OAI.Yamabe.Monopole.GaugeCoveringGroup
import Mathlib.Tactic.FinCases

namespace OAI

/-!
# Factoring a gauge element by nodes
-/

set_option autoImplicit false

namespace Yamabe.Index.GaugeSign
open Monopole
open CoveringGaugeGroup

public noncomputable section

/-- Three gauge factors of a gauge element: A, B, and the remaining two nodes CD. -/
@[expose] def nodeFactor (i : Fin 3) (g : CoveringGaugeGroup) : CoveringGaugeGroup :=
  CoveringGaugeGroup.incl i (pr i g) * CoveringGaugeGroup.circle (if i = 2 then last g else 1)

lemma pr_nodeFactor (i j : Fin 3) (g : CoveringGaugeGroup) :
    pr j (nodeFactor i g) = if j = i then pr i g else 1 := by
  simp [nodeFactor]

lemma last_nodeFactor (i : Fin 3) (g : CoveringGaugeGroup) :
    last (nodeFactor i g) = if i = 2 then last g else 1 := by
  simp [nodeFactor]

lemma nodeFactor_one (i : Fin 3) : nodeFactor i 1 = 1 := by simp [nodeFactor]

lemma nodeFactor_prod (g : CoveringGaugeGroup) :
    nodeFactor 0 g * nodeFactor 1 g * nodeFactor 2 g = g := by
  apply CoveringGaugeGroup.ext
  · intro i
    fin_cases i <;> simp [pr_nodeFactor]
  · simp [last_nodeFactor]

lemma commute_nodeFactor {i : Fin 3} {a : CoveringGaugeGroup} (ha : pr i a = 1)
    (g : CoveringGaugeGroup) :
    Commute a (nodeFactor i g) := by
  apply (commute_incl a i (pr i g) ?_).mul_right (commute_circle a _)
  rw [ha]
  exact Commute.one_left _

end
end Yamabe.Index.GaugeSign

end OAI
