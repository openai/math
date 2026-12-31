module

public import OAI.NumberTheory.Langlands.LatticeModifications.LucentLight
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Erase
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.PriceBuild
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.LampBuild
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.StereoConstruction
import OAI.NumberTheory.Langlands.BT.World
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Closing packed tangent, price and lamp engines
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

universe u

attribute [local instance] Crystal.stereoAPI tangentAPI

theorem priceClosed : PriceAPI.{u} := by
  exact priceBuild

theorem lampClosed : LampAPI.{u} := by
  exact lampBuild

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
