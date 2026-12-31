module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.BudgetAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Console.Diagonal
import OAI.Logic.Langlands.Deliver

/-!
# Unconditional budget allocation
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Console

public theorem budget : BudgetLaw := by
  exact proveBudget

end OAI.NumberTheory.Langlands.LatticeModifications.Console
