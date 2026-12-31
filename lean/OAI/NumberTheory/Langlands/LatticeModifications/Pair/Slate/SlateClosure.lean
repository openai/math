module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Slate
import OAI.ArithmeticGeometry.Langlands.Scribe.Pair
import OAI.Logic.Langlands.RealizationClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Rank amalgamation

A few implementation variants follow.

* Surface, Mark: PP construction, order-detection.
* Weight, Stroke: length calculation. We keep the weight δ and
  stroke (= visible contribution, subtracting weight at zero)
  calculus for general sources equipped with hidden and/or visible
  coordinate arrows, not just for a subobject of a direct sum.
  In these terms additivity is really telescoping.
* Measure: combine these two parts to get monotone PP length; read
  the diagonal (or a general graph predicate) intersected with kernels
  as a weight. Rather than defining all the base constraints, one
  can already see kernel sizes by taking the graph arrow to be zero.
* Diagonal: pass to a realization and get an actual diagonal.
  This has the precise size formula for intersection with kernels
  (thus would also recover the general formula, since every subobject
  is such a kernel and L is exact).
* Balance: whenever two projections capture balanced lengths, the
  diagonal projects isomorphically along each, giving a comparison.
* Pair: apply this to binary product categories, then this file closes.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open ArithmeticGeometry.Langlands

theorem Slate.proved : Slate := by
  exact Scribe.slate

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
