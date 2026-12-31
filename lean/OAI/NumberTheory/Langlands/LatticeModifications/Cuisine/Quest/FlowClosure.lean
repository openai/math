module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Flow
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Fruit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseKey
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RidgeClosure

/-!
# Quest closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

theorem kitFlow [Serre.Available.{0}] : KitFlow := by
  exact @flow_of _ PIT.crosswind PIT.haulReady PIT.bareHand PIT.openWater Ridge.low_shuttle

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
