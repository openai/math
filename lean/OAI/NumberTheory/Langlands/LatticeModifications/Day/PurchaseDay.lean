module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Procurement.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Buy
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Ambassador
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Day.DelightDay

/-! # Procurement deployment -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day
open Solo _root_.Filter
open scoped AG.Concrete Concrete

theorem procurement [DayKit] [Reamp.{0}] :
    ∀ᶠ t in daytime, Stay.Procurement t.W t.d := by
  filter_upwards [delight, weather] with t g w
  have := t.airport
  have := w.1
  exact Stay.procure g Desk.selfService

end OAI.NumberTheory.Langlands.LatticeModifications.Day
