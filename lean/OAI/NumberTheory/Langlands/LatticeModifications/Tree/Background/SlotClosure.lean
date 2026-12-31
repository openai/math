module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.Slot
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.SlotProof
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.DG.DeepClose

/-!
# Unary-slot boxes: closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

theorem slotTheorem : SlotTheorem := by
  have := DG.roofLaw
  intro _ _ _ i
  exact slotTheorem_aux i

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
