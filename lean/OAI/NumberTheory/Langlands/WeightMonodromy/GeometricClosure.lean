module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.ComparisonAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Positive
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.GoodProof
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical
open scoped ArithmeticGeometry.Langlands.Geo.Canonical

theorem geometricArithmetic : GeometricArithmetic := by
  let := goodPrimeTheorem
  let := derive_goodPrimeConsequences
  exact Exact.arithmetic

end OAI.NumberTheory.Langlands.WeightMonodromy
