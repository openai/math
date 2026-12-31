module

public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.NumberTheory.Langlands.EN.HeatSplitAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.EvalAPI

/-!
# Grouped API: core compression results

For downstream packages needing many of these results at once.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN

class BandClass : Prop where
  toReadingComparisonResults : ReadingComparisonResults
  toHeatSplitAPI : HeatSplitAPI
  toActAPI : ActAPI
  toReadAPI : ReadAPI
  toThermalAPI : ThermalAPI
  toThermalNaturalAPI : ThermalNaturalAPI
  toRealAPI : RealAPI
  toFiniteAPI : FiniteAPI
  toRayAPI : RayAPI
  toPadAPI : PadAPI
  toStructuralAPI : StructuralAPI
  toSpliceAPI : SpliceAPI
  toEvalAPI : EvalAPI

attribute [instance 100]
  BandClass.toReadingComparisonResults
  BandClass.toHeatSplitAPI
  BandClass.toActAPI
  BandClass.toReadAPI
  BandClass.toThermalAPI
  BandClass.toThermalNaturalAPI
  BandClass.toRealAPI
  BandClass.toFiniteAPI
  BandClass.toRayAPI
  BandClass.toPadAPI
  BandClass.toStructuralAPI
  BandClass.toSpliceAPI
  BandClass.toEvalAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
