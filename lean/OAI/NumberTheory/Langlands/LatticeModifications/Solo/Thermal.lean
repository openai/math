module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Thermostat
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Solar
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Day.DayCaloric

/-! # Deployment of appointment calibration -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open _root_.Filter
open scoped AG.Concrete Concrete

theorem thermal [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, Thermostat t.W := by
  let := cableKit
  filter_upwards [weather, Day.caloric, Day.delicious] with t both cal deli
  let := both.1
  exact thermostat (fun d => cal d.p d.strong d.e d.pol d.l)
    (fun d => deli d.p d.strong d.e d.pol d.l)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
