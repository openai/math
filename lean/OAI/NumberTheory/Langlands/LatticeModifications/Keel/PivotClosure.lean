module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Pivot
import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Ballast.Lift
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-!
Pivot activation.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

theorem pivotLaw : PivotLaw := by
  exact Ballast.pivotLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
