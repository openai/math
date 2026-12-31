module

public import OAI.NumberTheory.Langlands.PNT.IndexBound.Index
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.PNT.HeckeVP.HeckeRegion
import OAI.NumberTheory.Langlands.PNT.IndexProof

/-!
# Index closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

theorem indexBound : IndexBound := by
  have := heckePNT
  exact indexBound_of (fun _ _ _ _ => HeckeVP.finite_law)

end OAI.NumberTheory.Langlands.PNT
