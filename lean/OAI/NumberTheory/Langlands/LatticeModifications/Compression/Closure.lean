module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PatchAPI

import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PadClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PatchClosure
import OAI.NumberTheory.Langlands.SpliceClosure

/-!
# Activating the compression toolkit

Closed APIs (except `DetectorAPI` and `TwiceAPI`, separate closures).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure

attribute [local instance] EN.readingComparisonResults

@[local instance]
public theorem actAPI : ActAPI := by
  exact Compression.actAPI

@[local instance]
public theorem readAPI : ReadAPI := by
  exact Compression.readAPI

@[local instance]
public theorem thermalNaturalAPI : ThermalNaturalAPI := by
  exact Compression.thermalNaturalAPI

@[local instance]
public theorem thermalAPI : ThermalAPI := by
  exact Compression.thermalAPI

@[local instance]
public theorem realAPI : RealAPI := by
  exact Compression.realAPI

@[local instance]
public theorem rayAPI : RayAPI := by
  exact Compression.rayAPI

@[local instance]
public theorem finiteAPI : FiniteAPI := by
  exact Compression.finiteAPI

@[local instance]
public theorem padAPI : PadAPI := by
  exact Compression.padAPI

@[local instance]
public theorem structuralAPI : StructuralAPI := by
  exact Compression.structuralAPI

@[local instance]
public theorem patchAPI : PatchAPI := by
  exact Compression.patchAPI

@[local instance]
public theorem spliceAPI : SpliceAPI := by
  exact Compression.spliceAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
