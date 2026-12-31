module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ovation
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CitrusClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Hue
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BonfireClosure

/-! Availability. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open Wall
open _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem ovation : ∀ᶠ t in daytime, t.c.Ovation := by
  refine eventually_r (P := fun r => r.citrus.Ovation) ?_
  let q := Reservoir.wellspring
  filter_upwards [q.fits, q.high Opera.gallery] with r flows high
  exact Census.ovation (Closure.citrus_basic r flows.toFlows)
    (Closure.citrus_grafts r) Closure.bonfireAPI high

theorem encore :
    ∀ᶠ t in daytime, ∀ p (l : t.S.Scope p), Opera.Applause l t.c := by
  filter_upwards [ovation] with t h p l
  let := haveBridge
  exact h.applause (l.portrait Unit)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
