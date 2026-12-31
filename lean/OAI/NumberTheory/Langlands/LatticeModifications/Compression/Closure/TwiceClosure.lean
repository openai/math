module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.TwiceAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure

/-! # Closing two-stage compression -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure

public theorem twiceAPI : TwiceAPI := by
  have := EN.readingComparisonResults
  have := rayAPI
  have := realAPI
  have := readAPI
  have := thermalAPI
  exact Twice.twiceAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
