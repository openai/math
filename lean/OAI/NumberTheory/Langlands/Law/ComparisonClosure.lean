module

public import OAI.NumberTheory.Langlands.Law.Comparison
import OAI.NumberTheory.Langlands.Law.ComparisonProof
import OAI.NumberTheory.Langlands.Law.Swap.Closure
import OAI.NumberTheory.Langlands.Transverse.Closure

namespace OAI.NumberTheory.Langlands.Law

public instance comparisonAPI [Serre.Available.{0}] : ComparisonAPI := by
  have := Transverse.approxAPI
  exact proveComparison

end OAI.NumberTheory.Langlands.Law
