module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daisle
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Glow
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.CafeClosure

/-!
# Uniform agendas in the day
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open Twilight
open scoped AG.Concrete Concrete

theorem daisle [DayKit] : ∀ᶠ t in daytime, Daisle t.S t.W.bg t.W.good := by
  have := vesper
  filter_upwards [ecology, cafe] with t h guide
  exact glow guide.1 (fun _ _ => h.income)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
