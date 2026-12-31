module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.ComparisonStrict
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayClosure
import OAI.NumberTheory.Langlands.StrictProof
import OAI.NumberTheory.Langlands.WeightMonodromy.TraceClosure
import OAI.NumberTheory.Langlands.FRep.TensorMatch.Full

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical LocalWD.Canonical

theorem strictCompatibility : StrictCompatibility := by
  exact @strict_of_away _ traceTheorem arithmeticDual awayComparison FRep.TensorMatch.full

end OAI.NumberTheory.Langlands.WeightMonodromy
