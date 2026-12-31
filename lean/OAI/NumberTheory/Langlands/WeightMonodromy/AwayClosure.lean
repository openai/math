module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.ComparisonAPI
public import OAI.NumberTheory.Langlands.ComparisonLabelBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.AwayProof
import OAI.NumberTheory.Langlands.WeightMonodromy.RebuildClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.JordanClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical LocalWD.Canonical

theorem arithmeticDual : ArithmeticDual := by
  let := labelTheorem
  let := weightTheorem
  exact Exact.dual

theorem awayComparison : AwayComparison := by
  let := labelTheorem
  let := weightTheorem
  let := reconstruction
  let := singleAwayTheorem
  let := coinvar
  exact Exact.away_proof

end OAI.NumberTheory.Langlands.WeightMonodromy
