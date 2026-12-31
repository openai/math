module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Border
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BorderClosure

/-!
# Border for Era wages at deployment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open _root_.Filter
open scoped AG.Concrete Concrete

/-- Ingress for the wages in this deployment. -/
theorem ingress [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p → ∀ l : t.S.Scope p,
      Ingress.Border (t.c.emblem l) (t.W.fleet p) := by
  filter_upwards [Day.eventually_r Closure.border] with t h p hp l
  exact h (t.W.rigorous p) (t.W.sweep p) hp l

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
