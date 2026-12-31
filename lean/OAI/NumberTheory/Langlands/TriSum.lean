module

public import OAI.NumberTheory.Langlands.MassSplit

/-!
# Taking binary sums of triangles

The octahedral axioms imply the sum of two triangles is a triangle.
We record this for `TriCat`, paying attention that that interface doesn't
include, say, the shift on morphisms.
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits

namespace TriCat

variable {C : TriCat} {X Y Z U V W : C}

lemma tri.with_section {f : X ⟶ Y} {g : Y ⟶ Z} (h : C.tri f g)
    {s : Z ⟶ Y} (hs : s ≫ g = 𝟙 Z) :
    ∃ e : Y ≅ X ⊞ Z, f ≫ e.hom = biprod.inl ∧ s ≫ e.hom = biprod.inr := by
  obtain ⟨r,hr⟩ := h.splits_iff.mpr ⟨_,hs⟩
  let r' := r - g ≫ s ≫ r
  have hr' : f ≫ r' = 𝟙 X := by
    unfold r'
    rw [Preadditive.comp_sub, hr, ← Category.assoc, h.comp,
      zero_comp, sub_zero]
  have z : s ≫ r' = 0 := by
    unfold r'
    rw [Preadditive.comp_sub, ← Category.assoc, hs, Category.id_comp,
      sub_self]
  obtain ⟨e,he⟩ := h.iso_biprod hr'
  refine ⟨e, ?_, ?_⟩ <;> rw [he]
  · apply biprod.hom_ext <;> simp [hr', h.comp]
  · apply biprod.hom_ext <;> simp [hs, z]

lemma tri.inl {f : X ⟶ Y} {g : Y ⟶ Z} (h : C.tri f g) (V : C) :
    C.tri (f ≫ biprod.inl) (biprod.map g (𝟙 V)) := by
  obtain ⟨T,j,t⟩ := C.cone (f ≫ (biprod.inl : Y ⟶ Y ⊞ V))
  obtain ⟨_,b,tr,one,two⟩ := h.oct (C.biprod_tri Y V) t
  have sec : (biprod.inr ≫ j) ≫ b = 𝟙 V := by simp [two]
  obtain ⟨e,l,r⟩ := tr.with_section sec
  refine t.of_iso (Iso.refl _) (Iso.refl _) e (by simp) ?_
  rw [Iso.refl_hom, Category.id_comp]
  apply biprod.hom_ext'
  · rw [← Category.assoc, one, Category.assoc, l, biprod.inl_map]
  · rw [← Category.assoc, r, biprod.inr_map, Category.id_comp]

lemma tri.inr {f : U ⟶ V} {g : V ⟶ W} (h : C.tri f g) (Y : C) :
    C.tri (f ≫ biprod.inr) (biprod.map (𝟙 Y) g) := by
  refine (h.inl Y).of_iso (Iso.refl _) (biprod.braiding _ _) (biprod.braiding _ _) ?_ ?_
  all_goals ext <;> simp

lemma tri.biprod_map {f : X ⟶ Y} {g : Y ⟶ Z} {f' : U ⟶ V} {g' : V ⟶ W}
    (h : C.tri f g) (k : C.tri f' g') :
    C.tri (biprod.map f f') (biprod.map g g') := by
  obtain ⟨T,j,t⟩ := C.cone (biprod.map f f')
  have tri : C.tri (biprod.inl ≫ biprod.map f f') (biprod.map g (𝟙 V)) := by
    rw [biprod.inl_map]
    exact h.inl _
  obtain ⟨a,b,tr,one,two⟩ := (C.biprod_tri X U).oct t tri
  have eq : a = f' ≫ biprod.inr := by
    simpa using congrArg (biprod.inr ≫ ·) one.symm
  rw [eq] at tr
  obtain ⟨e,he⟩ := tr.cone_iso (k.inr Z)
  refine t.of_iso (Iso.refl _) (Iso.refl _) e (by simp) ?_
  rw [← two, Category.assoc, he]
  ext <;> simp

lemma ext.biprod (h : C.ext X Y Z) (k : C.ext U V W) :
    C.ext (X ⊞ U) (Y ⊞ V) (Z ⊞ W) := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  exact (h.biprod_map k).ext

end TriCat

namespace Cuts

variable {C : TriCat.{0}} {P : Cuts C} {p : ℝ} {X Y Z U V W : C}

lemma IsCut.biprod (h : P.IsCut p X Y Z) (k : P.IsCut p U V W) :
    P.IsCut p (X ⊞ U) (Y ⊞ V) (Z ⊞ W) :=
  ⟨P.high_ext (C.biprod_tri _ _).ext h.high k.high,
    P.low_ext (C.biprod_tri _ _).ext h.low k.low, h.ext.biprod k.ext⟩

lemma lower_biprod (P : Cuts C) (p : ℝ) (X Y : C) :
    Nonempty (P.lower p (X ⊞ Y) ≅ P.lower p X ⊞ P.lower p Y) :=
  ((P.cut p X).biprod (P.cut p Y)).lower

end Cuts

end OAI.NumberTheory.Langlands
