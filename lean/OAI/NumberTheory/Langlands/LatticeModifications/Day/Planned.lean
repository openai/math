module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Planning
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay

/-!
# Planner, day closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem planner :
    ∀ᶠ t in daytime, Legation.Planner t.W := by
  exact ecology.mono fun _ h => Legation.planner h

end OAI.NumberTheory.Langlands.LatticeModifications.Day
