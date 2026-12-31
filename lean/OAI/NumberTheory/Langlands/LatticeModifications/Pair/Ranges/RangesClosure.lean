module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Ranges
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Arrange
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.Probe.Closure

/-! Closure: interior grid ranges. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

public theorem Ranges.proved : Ranges := by
  have := Price.initialAPI_closed
  exact ranges

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
