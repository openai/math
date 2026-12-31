module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.ComparisonAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.ExactProof
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.RebuildClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.GeometricClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.TraceClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.NumberTheory.Langlands.WeightMonodromy.GoodProof
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical LocalWD.Canonical
open scoped ArithmeticGeometry.Langlands.Geo.Canonical

theorem exactComparison : ExactComparison := by
  let := goodPrimeTheorem
  let := derive_goodPrimeConsequences
  let := weightMonodromy
  let := periodBounds
  let := labelTheorem
  let := weightTheorem
  let := rankReconstruction
  let := awayComparison
  exact Exact.exact_proof

theorem uniformModels : UniformModels := by
  let := traceTheorem
  let := geometricArithmetic
  let := exactComparison
  let := boundedInertiaDescent
  let := weightMonodromy
  refine uniform_proof Exact.auxiliary ?_
  intro F _ _ p _ X h s v
  obtain ⟨w, hw⟩ := (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.weight h).weight_int s
  exact ⟨w, by simpa [hw] using ((_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace h v).pure s).pure⟩

end OAI.NumberTheory.Langlands.WeightMonodromy
