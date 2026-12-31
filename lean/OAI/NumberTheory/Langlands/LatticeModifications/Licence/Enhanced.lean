module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical

/-! # Reading enhanced equivalence on a licence -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG

variable {C D : DGCat.{0}} {G : Graph}

/-- An iso of dg categories with generator identification, as used on
a licence, gives an actual enhanced equivalence carrying the diagram. -/
theorem read_iso (e : C ≅ D) (g : G.Rep C.Obj) (X : Diag G.shape D)
    (u : Nonempty (g.post e.hom.h ≅ X.sketch)) :
    e.hom.h.IsEquivalence ∧
    Nonempty (e.inv.rep.comp e.hom.rep ≅ C.eta) ∧
    Nonempty (e.hom.rep.comp e.inv.rep ≅ D.eta) ∧
    Nonempty (e.hom.rep.comp g.diag ≅ X) := by
  refine ⟨inferInstance, ⟨(DMap.repComp _ _).symm ≪≫ ?_⟩,
    ⟨(DMap.repComp _ _).symm ≪≫ ?_⟩, ?_⟩
  · rw [e.hom_inv_id]
    exact DMap.repId C
  · rw [e.inv_hom_id]
    exact DMap.repId D
  · rw [sketch_iso, DGCat.Obj.sketch_comp, Graph.Rep.sketch_diag]
    exact u

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
