module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Viewer
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Facets.FacetsClosure
import OAI.NumberTheory.Langlands.Probe.Closure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

public theorem SparseLaw.proved : SparseLaw := by
  exact {
    toCanvasLaw := haveCanvasLaw
    toRFLaw := Test.rfLaw
    facets := Pair.Illum.Facets.proved }

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
