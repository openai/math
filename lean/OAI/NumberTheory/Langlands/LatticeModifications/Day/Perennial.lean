module
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CitrusClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Jubilee

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem census_basic : ∀ᶠ t in Day.daytime, t.c.Basic := by
  exact Day.eventually_r (P := fun r => r.citrus.Basic) <|
    Wall.Reservoir.wellspring.fits.mono fun r hr =>
      Closure.citrus_basic r hr.toFlows

theorem perennial :
    ∀ᶠ t in Day.daytime, ∀ ⦃p⦄ (l : t.S.Scope p), (t.c.emblem l).Perennial := by
  filter_upwards [census_basic] with t hc p l
  exact Census.perennial hc l

end OAI.NumberTheory.Langlands.LatticeModifications.Day
