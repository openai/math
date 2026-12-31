module

public import OAI.NumberTheory.Langlands.DG.DMapH

/-!
# Marked translations

A `Mark` is an enhanced endofunctor with a section (arrow from the
identity). The pointwise compatibility used in our collapse arguments
is `Backs`. A family with `Law` is parametrized by an effective monoid;
it gives an `Action` (see `Mark/MarkPrice.lean`).

Note that these definitions don't require autoequivalences or inverses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory DG


structure Mark (C : DGCat.{0}) where
  T : Enh C C
  s : C.eta ⟶ T

namespace Mark
variable {C D B : DGCat.{0}} {E : Type}

abbrev h (m : Mark C) : C.Obj ⥤ C.Obj := m.T.h
abbrev obj (m : Mark C) : C.Obj → C.Obj := m.h.obj

def arrow (m : Mark C) (X) : X ⟶ m.obj X := atV m.s X

@[reassoc] theorem naturality (m : Mark C) {X Y : C.Obj} (f : X ⟶ Y) :
    f ≫ m.arrow Y = m.arrow X ≫ m.h.map f := by
  have e := (natH m.s).naturality f
  rw [C.eta_h_map] at e
  exact e

@[instance_reducible] def relax (m : Mark C) : 𝟭 C.Obj ⟶ m.h where
  app := m.arrow
  naturality _ _ := m.naturality

def Backs (m : Mark C) (n : Mark D) (F : C.Obj ⥤ D.Obj) : Prop :=
  ∀ X, ∃ i : F.obj (m.obj X) ≅ n.obj (F.obj X),
    F.map (m.arrow X) ≫ i.hom = n.arrow (F.obj X)

def BacksMap (m : Mark C) (n : Mark D) (F : C ⟶ D) : Prop := m.Backs n F.h

theorem Backs.refl (m : Mark C) : m.Backs m (𝟭 C.Obj) :=
  fun _ => ⟨Iso.refl _, Category.comp_id _⟩

theorem Backs.trans {m : Mark C} {n : Mark D} {p : Mark B} {F G}
    (f : m.Backs n F) (g : n.Backs p G) : m.Backs p (F ⋙ G) := by
  intro X
  obtain ⟨i,e⟩ := f X
  obtain ⟨j,e'⟩ := g (F.obj X)
  refine ⟨G.mapIso i ≪≫ j, ?_⟩
  change G.map _ ≫ G.map _ ≫ _ = p.arrow (G.obj (F.obj X))
  rw [← Category.assoc, ← G.map_comp, e, e']

theorem Backs.ofIso {m : Mark C} {n : Mark D} {F G}
    (f : m.Backs n F) (i : F ≅ G) : m.Backs n G := by
  intro X
  obtain ⟨j,e⟩ := f X
  refine ⟨i.symm.app _ ≪≫ j ≪≫ n.h.mapIso (i.app _), ?_⟩
  change _ ≫ i.inv.app _ ≫ j.hom ≫ n.h.map (i.hom.app X) = _
  rw [i.inv.naturality_assoc, ← Category.assoc (F.map _), e, ← n.naturality,
    Iso.inv_hom_id_app_assoc]

theorem Backs.zero {m : Mark C} {n : Mark D} {F : C.Obj ⥤ D.Obj} [F.PreservesZeroMorphisms]
    (f : m.Backs n F) {X} (z : m.arrow X = 0) : n.arrow (F.obj X) = 0 := by
  obtain ⟨_,e⟩ := f X
  rw [← e, z, F.map_zero, Limits.zero_comp]

theorem Backs.iso {m : Mark C} {n : Mark D} {F}
    (f : m.Backs n F) {X} (z : IsIso (m.arrow X)) : IsIso (n.arrow (F.obj X)) := by
  obtain ⟨_,e⟩ := f X
  rw [← e]
  infer_instance

theorem BacksMap.refl (m : Mark C) : m.BacksMap m (𝟙 C) :=
  (Backs.refl m).ofIso (DMap.hId C).symm

theorem BacksMap.trans {m : Mark C} {n : Mark D} {p : Mark B} {F G}
    (f : m.BacksMap n F) (g : n.BacksMap p G) : m.BacksMap p (F ≫ G) :=
  (Backs.trans f g).ofIso (F.hComp G).symm

theorem backsMap_mk (m : Mark C) (n : Mark D) (F : Enh C D) :
    m.BacksMap n (DMap.mk F) ↔ m.Backs n F.h :=
  ⟨fun f => Backs.ofIso f (DMap.hMk _), fun f => f.ofIso (DMap.hMk _).symm⟩

def Self (m : Mark C) : Prop :=
  ∀ X, m.arrow (m.obj X) = m.h.map (m.arrow X)

structure Law [AddCommMonoid E] (M : E → Mark C) : Prop where
  zero (X) : IsIso ((M 0).arrow X)
  add (d e) (X) :
    ∃ i : (M (d+e)).obj X ≅ (M e).obj ((M d).obj X),
      (M (d+e)).arrow X ≫ i.hom = (M d).arrow X ≫ (M e).arrow ((M d).obj X)
  comm (d e) : (M d).Backs (M d) (M e).h
  self (d) : (M d).Self

end Mark
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
