module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Marketplace.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalMarket.Nation
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.LocalDay

/-!
# Marketplace day
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open _root_.Filter
open scoped AG.Concrete Concrete

theorem marketplace [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Marketplace t.W t.r t.d := by
  exact localMarket.mono fun _ => LocalMarket.marketplace

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
