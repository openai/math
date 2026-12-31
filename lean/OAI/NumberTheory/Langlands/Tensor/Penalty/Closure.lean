module

public import OAI.NumberTheory.Langlands.Tensor.Penalty.API
import OAI.NumberTheory.Langlands.Tensor.Penalty.Proof
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure

/-! # Penalty API closure -/

namespace OAI.NumberTheory.Langlands.Tensor.Penalty

public theorem penaltyAPI : API :=
  @api scoreAPI

end OAI.NumberTheory.Langlands.Tensor.Penalty
