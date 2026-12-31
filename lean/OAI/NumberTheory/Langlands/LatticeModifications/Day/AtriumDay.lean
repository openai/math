module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.EcologyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BountifulClosure

/-! # Ecology in daytime -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped AG.Concrete Concrete

theorem Day.ecology [DayKit] : ∀ᶠ t in Day.daytime, t.W.Ecology t.c := by
  have h : ∀ᶠ r in Wall.Reservoir.wellspring.full, r.citrus.Bountiful := by
    exact Closure.bountiful
  filter_upwards [Day.eventually_r (P := fun r => r.citrus.Bountiful) h] with t hc
  exact t.W.ecology t.hd _ hc

end OAI.NumberTheory.Langlands.LatticeModifications
