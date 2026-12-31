module

public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.API
import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Word
import OAI.NumberTheory.Langlands.Tensor.Penalty.Closure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure
import OAI.NumberTheory.Langlands.Tensor.SheetClosure

/-! # Scalar amplification closure -/

namespace OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify

public theorem amplifyAPI : API :=
  @api sheetAPI scoreAPI penaltyAPI

end OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify
