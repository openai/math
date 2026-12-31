module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick

/-! Cash path extracted from blend -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open CategoryTheory Cache DG

set_option backward.isDefEq.lazyProjDelta false

theorem align {C X Y : DGCat.{0}} {M : Type} {j : Enh C X}
    {n : Nick M X Y} {r : Nick M C Y}
    (i : n.pre j ≅ r) (m : M)
    {A : Enh X Y} (k : n.src ≅ A)
    (v : C.Obj) {u} (x : j.ob v ≅ u)
    {w : Y.Obj} (seat : A.ob u ⟶ w) (lease : r.src.ob v ⟶ w)
    (e : atV i.hom.src v ≫ lease =
      atV k.hom (j.ob v) ≫ A.h.map x.hom ≫ seat) :
    ∃ (b : A.ob u ⟶ r.src.ob v) (a : n.tgt.ob u ≅ r.tgt.ob v),
      seat = b ≫ lease ∧
      atV (k.inv ≫ n.cash m) u ≫ a.hom = b ≫ atV (r.cash m) v := by
  refine ⟨A.h.map x.inv ≫ atV k.inv (j.ob v) ≫ atV i.hom.src v,
    n.tgt.h.mapIso x.symm ≪≫ asIso (atV i.hom.tgt v), ?_, ?_⟩
  · rw [Category.assoc,Category.assoc,e,atV_inv_hom_id_assoc,
      ← Functor.map_comp_assoc,x.inv_hom_id,A.h.map_id,Category.id_comp]
  · change _ ≫ n.tgt.h.map x.inv ≫ atV i.hom.tgt v = _
    have sq : atV (n.cash m) (j.ob v) ≫ atV i.hom.tgt v =
        atV i.hom.src v ≫ atV (r.cash m) v := by
      rw [← atV_preMap]
      change atV ((n.pre j).cash m) v ≫ _ = _
      rw [← atV_comp,i.hom.comm m,atV_comp]
    rw [← atV_nat_assoc,atV_comp,Category.assoc,sq,Category.assoc,Category.assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
