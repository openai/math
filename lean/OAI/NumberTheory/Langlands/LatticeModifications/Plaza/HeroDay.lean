module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Hero
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.March
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubClosure

/-!
# Hero day
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open _root_.Filter
open scoped AG.Concrete Concrete

theorem hero [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Hero t.W t.r t.d := by
  have := Pair.ValueAPI.proved.{1,1}
  have := Pair.PlotAPI.proved.{1,1,1}
  filter_upwards [localMarket, Day.port] with t m port
  exact m.hero port

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
