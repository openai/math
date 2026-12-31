module

public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootUP

/-! Compatibility of a map with a sampling procedure. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open CategoryTheory DG Lab Filter

variable {I : Type} {U : UFrame I}
  {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {C D : DGCat.{0}}

structure Synced (A : I → Venue L) (B : I → Venue M)
    (s : C ⟶ (Catalog.family U A).bup.cat) (t : D ⟶ (Catalog.family U B).bup.cat)
    (F : C ⟶ D) (f : ∀ i, (A i).C ⟶ (B i).C) : Prop where
  cheap : Catalog.Cheap U A B f
  comm : CommSq F s t ((Catalog.family U A).bup.send (Catalog.family U B).bup id f)

namespace Synced

variable [BookLaw] [Price.InitialAPI]
  {A : I → Venue L} {B : I → Venue M}
  {s : C ⟶ (Catalog.family U A).bup.cat} {t : D ⟶ (Catalog.family U B).bup.cat}
  {F : C ⟶ D} {f : ∀ i, (A i).C ⟶ (B i).C}
  (h : Synced A B s t F f)
include h

theorem takes {X : C.Obj} {Y : D.Obj} {x : (Catalog.family U A).bup.pre.Obj}
    (take : Nonempty ((Catalog.family U A).bup.ob x ≅ s.obj X)) (img : F.obj X ≅ Y) :
    ∃ y, Nonempty ((Catalog.family U B).bup.ob y ≅ t.obj Y) ∧
      ∀ i, Nonempty ((f i).obj (x.1 i) ≅ y.1 i) := by
  let K := (Catalog.family U A).bup
  let L' := (Catalog.family U B).bup
  let u := K.send L' id f
  obtain ⟨g,c,p⟩ := h.cheap.via
  refine ⟨g.obj x,?_,fun i => ?_⟩
  · let a : (K.promote ≫ u).obj x ≅ (s ≫ u).obj X :=
      DMap.objComp K.promote u x ≪≫
      u.h.mapIso (DMap.objMk K.q x ≪≫ take.some) ≪≫
      (DMap.objComp s u X).symm
    have b : Nonempty ((g ≫ L'.promote).obj x ≅ (F ≫ t).obj X) := by
      rw [p,h.comm.w]
      exact ⟨a⟩
    exact ⟨(DMap.objMk L'.q _).symm ≪≫ (DMap.objComp g L'.promote x).symm ≪≫
      b.some ≪≫ DMap.objComp F t X ≪≫ t.h.mapIso img⟩
  · refine ⟨(f i).h.mapIso (((K.eval i).hArr).app x).symm ≪≫
      (DMap.objComp (K.small i) (f i) x).symm ≪≫ ?_⟩
    have h : g ≫ L'.small i = K.small i ≫ f i := c i
    rw [← h]
    exact DMap.objComp g (L'.small i) x ≪≫ ((L'.eval i).hArr).app _

/-- Synchronization backwards; use e.g. cheap componentwise inverses. -/
theorem back [IsIso F] {g : ∀ i, (B i).C ⟶ (A i).C} (cheap : Catalog.Cheap U B A g)
    (section_ : ∀ᶠ i in U.f, f i ≫ g i = 𝟙 _) :
    Synced B A t s (inv F) g := by
  let K := (Catalog.family U A).bup
  let L' := (Catalog.family U B).bup
  have fg := h.cheap.trans cheap
  have e : K.send L' id f ≫ L'.send K id g = 𝟙 _ :=
    (fg.uniq (h.cheap.via.trans cheap.via) (.of_forall fun _ => rfl)).symm.trans
      (fg.uniq (.id _) section_)
  refine ⟨cheap,⟨?_⟩⟩
  rw [IsIso.inv_comp_eq, ← Category.assoc, h.comm.w, Category.assoc, e, Category.comp_id]

end Synced
end OAI.NumberTheory.Langlands.LatticeModifications.Parade
