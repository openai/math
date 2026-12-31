module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Delicious
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.ServePlate
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Packed
import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.ThermostatClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.CloseVacuum
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.ShopClosure

/-!
# Actual stationary calorie closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

private theorem served :
    ∀ᶠ t in daytime, ∀ p, t.S.Strong p → ∀ e (h : (t.W.act p e).Polished) l,
      ((t.W.act p e).plate h t.W.shop l).Caloric ∧
      ((t.W.act p e).plate h t.W.shop l).Delicious := by
  have := sprintKit
  have := Supply.Vacuum.VacuumKit.proved
  have := Kiln.thermostatClosure
  have := Lander.shopFloorKit
  have := Dust.chartKit
  filter_upwards [ecology, perennial] with t eco per p hp e h l
  have pack := eco.gains t.hd per p hp e l
  have food := pack.toStock.pantry t.hd (per l) (eco.winter p hp l)
  constructor
  · intro I U y T W d m _ wide ok f u fit g i cv si
    exact food.calories pack.cafe.docks (pack.auth.scale T) wide ok u fit cv si
  · exact food.delicious pack.cafe.docks (fun _ => pack.auth.scale _)

theorem caloric :
    ∀ᶠ t in daytime, ∀ p, t.S.Strong p → ∀ e (h : (t.W.act p e).Polished) l,
      ((t.W.act p e).plate h t.W.shop l).Caloric := by
  exact served.mono fun _ a p hp e h l => (a p hp e h l).1

theorem delicious :
    ∀ᶠ t in daytime, ∀ p, t.S.Strong p → ∀ e (h : (t.W.act p e).Polished) l,
      ((t.W.act p e).plate h t.W.shop l).Delicious := by
  exact served.mono fun _ a p hp e h l => (a p hp e h l).2

end OAI.NumberTheory.Langlands.LatticeModifications.Day
