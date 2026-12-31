module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Conference
import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Congressional
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch

/-!
# Conference day closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem congress :
    ∀ᶠ t in daytime, Legation.Congress t.W := by
  have := themeGrow
  exact ecology.mono fun _ h => Legation.congress h

end OAI.NumberTheory.Langlands.LatticeModifications.Day
