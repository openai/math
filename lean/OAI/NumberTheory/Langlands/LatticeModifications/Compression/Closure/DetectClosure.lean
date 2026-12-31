module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.DetectorAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.DetectProof
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure

/-! # Closing the compression detector -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure

public theorem detectorAPI : DetectorAPI := by
  have := EN.readingComparisonResults
  have := structuralAPI
  have := realAPI
  have := readAPI
  have := thermalAPI
  exact Compression.detectorAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
