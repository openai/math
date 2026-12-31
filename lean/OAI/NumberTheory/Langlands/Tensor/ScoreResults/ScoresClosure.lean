module

public import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Target
import OAI.NumberTheory.Langlands.Tensor.ScoreResults.ScoresProof
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

public theorem scoreRules : ScoreRules := by
  exact @of_api scoreAPI placementAPI

end OAI.NumberTheory.Langlands.Tensor.ScoreResults
