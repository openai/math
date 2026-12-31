module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.ComparisonAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.CriterionProof
import OAI.NumberTheory.Langlands.WeightMonodromy.GeometricClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Final
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical
open scoped ArithmeticGeometry.Langlands.Geo.Canonical

theorem arithmeticCriterion : ArithmeticCriterion := by
  let := geometricArithmetic
  let := Hodge.Weighted.arithmeticTheorem
  exact Exact.criterion

end OAI.NumberTheory.Langlands.WeightMonodromy
