module

public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
import OAI.NumberTheory.Langlands.Tensor.SheetProof.SheetProof
import OAI.NumberTheory.Langlands.Tensor.Price.Translation
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure

/-! # Closure: countable sheet price API -/

public section
namespace OAI.NumberTheory.Langlands.Tensor

theorem sheetAPI : SheetAPI where
  sheet hp := by
    have := placementAPI
    have := scoreAPI
    exact SheetProof.sheetLaw hp fun hna _ _ hg => hp.eval_shift hna hg

end OAI.NumberTheory.Langlands.Tensor
