module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Brill
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Docket

/-!
Closure: broad BP.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller

theorem brillLaw : BrillLaw := by
  exact ⟨issues, docket, same⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller
