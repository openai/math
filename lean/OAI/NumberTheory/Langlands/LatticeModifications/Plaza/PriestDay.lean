module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Priest
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Bless
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Opening
import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.RectorClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Day.DelightDay

/-!
# Priest day
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open _root_.Filter
open scoped AG.Concrete Concrete

theorem priest [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, Priest t.W t.r t.d := by
  filter_upwards [Day.port, Day.delight, Solo.weather] with t port g w
  have := w.1
  have := Atrise.rectorAPI
  exact bless Solo.Desk.selfService port g (fun _ hp => hp.opens)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
