module

public import OAI.NumberTheory.Langlands.ComparisonAPI
import OAI.NumberTheory.Langlands.FRep.ArithmeticMatch
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelClosure

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

theorem arithmeticComparison : ArithmeticComparison := by
  let := labelTheorem
  exact
    { compare := fun hx hy h => h.tensorMatch hx hy
      withTate := fun hx hy h ht =>
        h.withTate.tensorMatch hx.withTate hy.withTate ht.withTate }

end OAI.NumberTheory.Langlands.WeightMonodromy
