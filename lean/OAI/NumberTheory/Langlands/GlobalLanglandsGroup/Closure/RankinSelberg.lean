module

public import OAI.NumberTheory.Langlands.ProductAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ZerosClosure
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Forward
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Ramanujan
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.RS.ProductTheorem

/-! Rankin–Selberg theorems. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open HeckeLFunctions

variable (F : Type) [Field F] [NumberField F]

/-- Rankin–Selberg analytic theorem including pole criterion. -/
theorem rankin : RS.Theorem F := by
  obtain ⟨_, _, T, _⟩ := existsTower
  have := EnoughSpectra.proved
  have := weak T
  have := twist T
  exact rsTheorem T.K (.of (algebraMap ℚ F))

theorem rankin_product : RS.ProductTheorem F := by
  exact RS.haveProductTheorem F (rankin F) (fun n _ => ramanujan F n le_top)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
