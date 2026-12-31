module

public import OAI.NumberTheory.Langlands.Tensor.ScoreBudgetAPI.Budget
import OAI.NumberTheory.Langlands.Tensor.BudgetProof
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure

/-!
# Closure of ScoreBudgetAPI
-/

public section
namespace OAI.NumberTheory.Langlands.Tensor

theorem scoreBudgetAPI : ScoreBudgetAPI :=
  @scoreBudgetOfScore scoreAPI

end OAI.NumberTheory.Langlands.Tensor
