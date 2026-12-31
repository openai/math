module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Annual
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.RollClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Fast
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.DynoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.EnvelopeClosure

/-!
# Quest closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

theorem annualAnchor [Serre.Available.{0}] : AnnualAnchor := by
  let := rollLaw
  let := license
  let := envelopeLaw
  exact ⟨fun good enough runs => Fast.ground good enough runs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
