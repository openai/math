module
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Insurance
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Pair
import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Replay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.DelightDay
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar.Closure

/-! # Duo issuance -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticShtukas

open _root_.Filter
open scoped AG.Concrete Concrete

theorem insurance [DayKit] [Reamp.{0}] :
    ∀ᶠ t in daytime, Storm.Insurance t.W t.d := by
  have := Twilight.vesper
  filter_upwards [delight, Cellar.duetEvening] with t g e
  exact Storm.issuance (Storm.prism _) g e

end OAI.NumberTheory.Langlands.LatticeModifications.Day
