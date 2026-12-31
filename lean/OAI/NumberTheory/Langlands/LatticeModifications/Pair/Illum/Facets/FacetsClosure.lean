module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Facets
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Espalier.FacetsProof
import OAI.NumberTheory.Langlands.Probe.Closure

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

public theorem Facets.proved (d : ℕ) : ∃ K b, Facets d K b := by
  exact Espalier.facets d

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
