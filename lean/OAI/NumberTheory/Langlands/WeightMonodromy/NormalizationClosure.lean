module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Normalization
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactLocalCompatibility
import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.NormalizationProof
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.CriterionClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelsFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.NumberTheory.Langlands.WeightMonodromy.GoodProof
import OAI.ArithmeticGeometry.Langlands.SplitGenericBasic
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open scoped Period.Canonical LocalWD.Canonical
open scoped Geo.Canonical

theorem reductionToEffective : ReductionToEffective := by
  let := goodPrimeTheorem
  let := derive_goodPrimeConsequences
  let := weightMonodromy
  let := exactLocalCompatibility
  let := exactComparison
  let := arithmeticCriterion
  let := labelledAPI
  let := weightTheorem
  apply Exact.reduction
  intro F _ _
  exact splitGenericPlaces_le_degreeOne

end OAI.NumberTheory.Langlands.WeightMonodromy
