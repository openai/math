module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearUp
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.ShopProof
import OAI.CategoryTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.RotorKit

/-!
# ShopFloorKit closure
-/

public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open _root_.OAI.CategoryTheory

attribute [local instance]
  Langlands.actionRealization
  rotorKit

theorem shopFloorKit : ShopFloorKit := by
  exact shopFloorProof

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
