module

public import OAI.Probability.Langlands.Amal.Pure
import OAI.Probability.Langlands.Amal.Realize
import OAI.CategoryTheory.Langlands.DenseClosure
import OAI.Logic.Langlands.Deliver

/-! From pure ranks to measured tensor realization. -/

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands

public instance TensorLawAPI.proved : TensorLawAPI := by
  have := tensorRealization.{0}
  exact tensorLawAPI

end OAI.Probability.Langlands.Amal
