module

public import OAI.NumberTheory.Langlands.TriCat.Stable
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Triangulated full subcategories

Stable predicates are replete; the triangles restrict to their full subcategories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat.Stable

open CategoryTheory Limits
open scoped ZeroObject

variable {C D : TriCat} {S : C → Prop} (h : C.Stable S)
include h

theorem of_iso {X Y} (hx : S X) (e : X ≅ Y) : S Y :=
  h.mid ((C.id₁ X).ext.of_iso (.refl _) e (.refl _)) hx h.zero

theorem iso {X Y} (e : X ≅ Y) : S X ↔ S Y :=
  ⟨fun x => h.of_iso x e, fun y => h.of_iso y e.symm⟩

theorem of_isZero {X} (hz : IsZero X) : S X :=
  h.of_iso h.zero hz.isoZero.symm

theorem preimage {F : D ⥤ C} (hf : Exact F) : D.Stable (fun X => S (F.obj X)) where
  zero := h.of_isZero (hf.isZero (isZero_zero _))
  left e := h.left (e.map hf)
  mid e := h.mid (e.map hf)
  right e := h.right (e.map hf)

local notation "P" => (@id (ObjectProperty C) S)

omit h in
theorem zero_iff (X : (P).FullSubcategory) : IsZero X ↔ IsZero X.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨fun e => congr(($e).hom), ObjectProperty.hom_ext _⟩

/-- The full subcategory as a `TriCat`. Objects are pairs `⟨obj, property⟩`. The relation
on maps is definitionally the relation downstairs. -/
def full : TriCat :=
  haveI : HasZeroObject (P).FullSubcategory :=
    ⟨⟨⟨0, h.zero⟩, (zero_iff _).mpr (isZero_zero _)⟩⟩
  { Obj := (P).FullSubcategory
    cat := inferInstance
    tri f g := C.tri f.hom g.hom
    comp' t := by exact (P).hom_ext t.comp
    of_iso' a b c t e e' := by
      exact t.of_iso ((P).ι.mapIso a) ((P).ι.mapIso b) ((P).ι.mapIso c)
        (congr(($e).hom)) (congr(($e').hom))
    iso₁' t z := by exact (ObjectProperty.isIso_hom_iff _).mp (t.iso₁ ((zero_iff _).mp z))
    iso₂' t z := by exact (ObjectProperty.isIso_hom_iff _).mp (t.iso₂ ((zero_iff _).mp z))
    cone {X Y} f := by
      obtain ⟨Z, g, t⟩ := C.cone f.hom
      exact ⟨⟨Z, h.right t.ext X.property Y.property⟩, ⟨g⟩, t⟩
    fiber {Y Z} g := by
      obtain ⟨X, f, t⟩ := C.fiber g.hom
      exact ⟨⟨X, h.left t.ext Y.property Z.property⟩, ⟨f⟩, t⟩
    susp' t s := by
      have z := (zero_iff _).mp (isZero_zero (P).FullSubcategory)
      exact (t.susp s).tri.of_iso (.refl _) z.isoZero.symm (.refl _)
        (z.eq_of_tgt _ _) ((isZero_zero _).eq_of_src _ _)
    oct' t s r := by
      obtain ⟨a, b, e, p, q⟩ := t.oct s r
      exact ⟨⟨a⟩, ⟨b⟩, e, (P).hom_ext p, (P).hom_ext q⟩
    coct' t s r := by
      obtain ⟨a, b, e, p, q⟩ := t.coct s r
      exact ⟨⟨a⟩, ⟨b⟩, e, (P).hom_ext p, (P).hom_ext q⟩
    split X Z := by
      obtain ⟨Y, f, g, r, s, e, p, q⟩ := C.split X.obj Z.obj
      exact ⟨⟨Y, h.mid e.ext X.property Z.property⟩, ⟨f⟩, ⟨g⟩, ⟨r⟩, ⟨s⟩, e,
        (P).hom_ext p, (P).hom_ext q⟩ }

/-- Inclusion of the full subcategory. -/
def ι : h.full ⥤ C := (P).ι

instance : h.ι.Full := inferInstanceAs (P).ι.Full

instance : h.ι.Faithful := inferInstanceAs (P).ι.Faithful

theorem exact_ι : Exact h.ι :=
  fun _ _ _ _ _ t => t

/-- Lift into the full subcategory. -/
def lift (F : D ⥤ C) (hf : ∀ X, S (F.obj X)) : D ⥤ h.full :=
  (P).lift F hf

theorem exact_lift {F : D ⥤ C} (he : Exact F) (hf : ∀ X, S (F.obj X)) :
    Exact (h.lift F hf) :=
  fun _ _ _ _ _ t => he t

theorem full_tri {X Y Z : h.full} {f : X ⟶ Y} {g : Y ⟶ Z} :
    h.full.tri f g ↔ C.tri f.hom g.hom :=
  Iff.rfl

theorem full_ext {X Y Z : h.full} :
    h.full.ext X Y Z ↔ C.ext X.obj Y.obj Z.obj := by
  refine ⟨fun e => e.map h.exact_ι, ?_⟩
  rintro ⟨f, g, t⟩
  exact ⟨⟨f⟩, ⟨g⟩, t⟩

end OAI.NumberTheory.Langlands.TriCat.Stable
