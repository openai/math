module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CotangentSlopeLaw.Slope
import OAI.NumberTheory.Langlands.SlopeProof
import OAI.NumberTheory.Langlands.AG.EQC.BudgetGraph
import OAI.NumberTheory.Langlands.AG.ProperDescentClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-!
Closure of cotangent slope bounds.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem cotangentSlopeLaw : CotangentSlopeLaw := by
  have := AG.Grass.api
  exact @cotangentSlopeLaw_of_budgets
    (fun R => AG.properDescent R.k) (fun R => AG.EQC.budgetGraphAPI R.p)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
