module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.BandClass.Band
import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure
import OAI.NumberTheory.Langlands.EN.HeatSplitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PadClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Eval
import OAI.NumberTheory.Langlands.SpliceClosure

/-! # Closing the grouped compression API -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN

attribute [local instance]
  readingComparisonResults
  heatSplitAPI
  actAPI
  readAPI
  thermalAPI
  thermalNaturalAPI
  realAPI
  finiteAPI
  rayAPI
  padAPI
  structuralAPI
  spliceAPI
  evalAPI

theorem bandClass : BandClass := by
  constructor <;> infer_instance

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
