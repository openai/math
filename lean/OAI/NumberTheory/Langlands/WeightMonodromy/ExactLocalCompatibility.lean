module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.WeightMonodromy.ComparisonStatement
import OAI.NumberTheory.Langlands.WeightMonodromy.ComparisonTheorem
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.CriterionClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelClosure
import OAI.NumberTheory.Langlands.FRep.TensorMatch.Full
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelsFinal

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical LocalWD.Canonical

theorem exactLocalCompatibility : ExactLocalCompatibility := by
  let := labelTheorem
  let := arithmeticDual
  let := arithmeticCriterion
  let := exactComparison
  let := uniformModels
  let := labelledAPI
  exact theoremB FRep.TensorMatch.full LabelledAPI.compare

end OAI.NumberTheory.Langlands.WeightMonodromy
