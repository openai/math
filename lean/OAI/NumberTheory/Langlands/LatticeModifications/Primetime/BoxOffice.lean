module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.BrokerSeat.Broker
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Campaign
import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.FloorClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LeaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.EncoreDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CoastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.PotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.AirClosure

/-!
# Booking Campaign Day closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

open _root_.Filter
open scoped AG.Concrete Concrete

attribute [local instance]
  PIT.openWater PIT.bareHand PIT.harborCore airAPI Cuisine.Tide.coast Cuisine.pot

theorem brokers [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, BrokerSeat t.W t.r t.d := by
  filter_upwards [Solo.weather, Day.port, Day.stage_booking, Day.press, Cambist.floors]
    with t ws stop stage press floor
  let := ws.1
  have companies : Companies t.W t.d := by
    intro P
    obtain ⟨h, sx, pass⟩ := stage P.p P.strong P.e P.l
    exact ⟨h, sx, pass.encore⟩
  exact brokerSeat Cuisine.Terminus.whistleClosure stop companies press floor

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
