module

public import OAI.NumberTheory.Langlands.LatticeModifications.Affine
public import OAI.NumberTheory.Langlands.AG.Gr.Stadium

import OAI.NumberTheory.Langlands.LatticeModifications.RelCoord
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Smooth

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.jet
open AG Space

public lemma stadium [AmpleAPI] (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    (n : ℕ) (E : Type) [Finite E] (l : ℕ) :
    Gr.Stadium (jet p k n E l) := by
  have g := (coord_openImm p k n E l).etale
  have h := AffSpace.smooth_π (pt k) (Digits n E 0 l)
  have sm : Smooth (toPt (jet p k n E l)) := g.smooth.comp h
  have fp := (AffSpace.fibersPureDim_π ..).etale
    h.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion g
  exact ⟨Gr.qp_of_sm sm ((isAffine ..).ample (.one _)), sm, _,
    (fibersPureDim_toPt_iff
      sm.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion _).mp fp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.jet
