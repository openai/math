module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Capsule.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.PressClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FairsDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.OvenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Thermal
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.RectorClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure

/-!
# Day clearance at a station
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open _root_.Filter

theorem capsule [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Capsule t.W t.r t.d := by
  have := Permafrost.press
  have := Atrise.rectorAPI
  filter_upwards [Solo.thermal, Solo.weather, Day.port, Day.crop_commission, Day.ovenPress]
    with t therm w port broker oven
  have := w.1
  have := w.2
  have := Solo.Morning.proved t.W
  exact .launch port broker oven

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
