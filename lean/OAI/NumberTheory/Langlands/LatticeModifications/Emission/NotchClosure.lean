module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Notch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.NotchProof
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidthClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast

/-!
# Notch closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

theorem notchLaw : NotchLaw := by
  exact @notchBuild DayLaw.proved haveCastLaw haveCanvasLaw spanLaw wireLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
