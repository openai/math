module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Primed
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Whistle
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseKey
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-!
# Terminus unary closure

Whistle is used on top of Coast and Available licences.
This thin wrapper pulls in the most upstream closures.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

attribute [local instance]
  PIT.illumination PIT.openWater PIT.harborCore PIT.bareHand XP.haveService

public theorem whistleClosure [Serre.Available.{0}] : Whistle := by
  exact solve

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
