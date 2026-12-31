module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Galley
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time

import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Packed
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Heating
import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Baking
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.ShopClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.FlueClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SunClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Strings.CrestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Closure

/-! Festivals every day. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open scoped AG.Concrete Concrete

attribute [local instance]
  sprintKit Lander.shopFloorKit Lander.gearUpKit Kiln.flueClosure
  Dust.chartKit sunKit Strings.crestKit themeGrow cableKit

theorem galley [DayKit] : ∀ᶠ t in Day.daytime, Galley t.W := by
  let := Soot.YearLaw.proved
  let := Soot.SootKit.proved
  filter_upwards [Day.ecology,Day.perennial] with t eco per p hp e l
  have w := eco.warranty p hp e l
  use w.polished
  rw [w.fuel]
  obtain ⟨_,awake⟩ := (eco.winter p hp l).awake
  have g := eco.gains t.hd per p hp e l
  exact (kitchen g.toStock t.hd (per l) awake).festival g.cafe.docks

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
