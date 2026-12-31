module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Supplement
import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.SupplementProof
import OAI.NumberTheory.Langlands.WeightMonodromy.NormalizationClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical LocalWD.Canonical
open scoped ArithmeticGeometry.Langlands.Geo.Canonical

theorem modelSupplement : ModelSupplement := by
  let := exactComparison
  let := weightTheorem
  exact Exact.supplement reductionToEffective

end OAI.NumberTheory.Langlands.WeightMonodromy
