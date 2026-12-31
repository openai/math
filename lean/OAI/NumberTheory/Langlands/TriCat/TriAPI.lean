module

public import OAI.NumberTheory.Langlands.TriCat
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Elementary manipulation of triangles

In particular, cones and fibers are unique up to (noncanonical)
isomorphism, triangle sequences are weakly exact, and triangles rotate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TriCat

universe u v w

open CategoryTheory Limits
open scoped ZeroObject

variable {C : TriCat.{u}}
variable {X Y Z X' Y' Z' U V W : C} {f : X ⟶ Y} {g : Y ⟶ Z}

/-! ## Triangle basics -/

lemma tri.ext (h : C.tri f g) : C.ext X Y Z := ⟨_, _, h⟩

@[reassoc]
lemma tri.comp (h : C.tri f g) : f ≫ g = 0 := C.comp' h

lemma tri.of_iso {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (h : C.tri f g) (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (h₁ : f ≫ b.hom = a.hom ≫ f' := by simp)
    (h₂ : g ≫ c.hom = b.hom ≫ g' := by simp) : C.tri f' g' :=
  C.of_iso' a b c h h₁ h₂

lemma ext.of_iso (h : C.ext X Y Z) (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') :
    C.ext X' Y' Z' := by
  obtain ⟨f, g, t⟩ := h
  exact ⟨a.inv ≫ f ≫ b.hom, b.inv ≫ g ≫ c.hom, t.of_iso a b c⟩

lemma tri.iso₁ (h : C.tri f g) : IsZero Z → IsIso f := C.iso₁' h
lemma tri.iso₂ (h : C.tri f g) : IsZero X → IsIso g := C.iso₂' h

lemma tri.oct {i : Y ⟶ U} {j : Z ⟶ V} {k : Z ⟶ W}
    (hf : C.tri f i) (hg : C.tri g k) (hj : C.tri (f ≫ g) j) :
    ∃ (a : U ⟶ V) (b : V ⟶ W), C.tri a b ∧ g ≫ j = i ≫ a ∧ j ≫ b = k :=
  C.oct' hf hg hj

lemma tri.coct {i : U ⟶ X} {j : V ⟶ X} {k : W ⟶ Y}
    (hf : C.tri i f) (hg : C.tri k g) (hj : C.tri j (f ≫ g)) :
    ∃ (a : U ⟶ V) (b : V ⟶ W), C.tri a b ∧ a ≫ j = i ∧ j ≫ f = b ≫ k :=
  C.coct' hf hg hj

lemma tri.oct_ext {i : Y ⟶ U} {j : Z ⟶ V} {k : Z ⟶ W}
    (hf : C.tri f i) (hg : C.tri g k) (hj : C.tri (f ≫ g) j) : C.ext U V W := by
  obtain ⟨_, _, h, _⟩ := hf.oct hg hj
  exact h.ext

lemma tri.coct_ext {i : U ⟶ X} {j : V ⟶ X} {k : W ⟶ Y}
    (hf : C.tri i f) (hg : C.tri k g) (hj : C.tri j (f ≫ g)) : C.ext U V W := by
  obtain ⟨_, _, h, _⟩ := hf.coct hg hj
  exact h.ext

lemma ext.assoc (h : C.ext X Y U) (k : C.ext Y Z W) :
    ∃ V, C.ext X Z V ∧ C.ext U V W := by
  obtain ⟨f, _, t⟩ := h
  obtain ⟨g, _, s⟩ := k
  obtain ⟨_, _, r⟩ := C.cone (f ≫ g)
  exact ⟨_, r.ext, t.oct_ext s r⟩

lemma ext.assoc' (h : C.ext Y Z W) (k : C.ext U W V) :
    ∃ X, C.ext X Z V ∧ C.ext Y X U := by
  obtain ⟨_, f, t⟩ := h
  obtain ⟨_, g, s⟩ := k
  obtain ⟨_, _, r⟩ := C.fiber (f ≫ g)
  exact ⟨_, r.ext, t.coct_ext s r⟩

lemma ext.iso₁ (h : C.ext X Y Z) (hZ : IsZero Z) : Nonempty (X ≅ Y) := by
  obtain ⟨f, _, t⟩ := h
  have := t.iso₁ hZ
  exact ⟨asIso f⟩

lemma ext.iso₂ (h : C.ext X Y Z) (hX : IsZero X) : Nonempty (Y ≅ Z) := by
  obtain ⟨_, g, t⟩ := h
  have := t.iso₂ hX
  exact ⟨asIso g⟩

variable (C) in
lemma id₁ (X : C) : C.tri (𝟙 X) (0 : X ⟶ 0) := by
  obtain ⟨_, f, t⟩ := C.fiber (0 : X ⟶ 0)
  have := t.iso₁ (isZero_zero _)
  exact t.of_iso (asIso f) (.refl _) (.refl _)

variable (C) in
lemma id₂ (X : C) : C.tri (0 : 0 ⟶ X) (𝟙 X) := by
  obtain ⟨_, f, t⟩ := C.cone (0 : 0 ⟶ X)
  have := t.iso₂ (isZero_zero _)
  exact t.of_iso (.refl _) (.refl _) (asIso f).symm

lemma tri.cone_iso {g' : Y ⟶ Z'} (h : C.tri f g) (k : C.tri f g') :
    ∃ e : Z ≅ Z', g ≫ e.hom = g' := by
  obtain ⟨a, _, t, ht, _⟩ := h.oct (C.id₁ _) (j := g') (by simpa)
  have := t.iso₁ (isZero_zero _)
  exact ⟨asIso a, by simpa using ht.symm⟩

lemma tri.fiber_iso {f' : X' ⟶ Y} (h : C.tri f g) (k : C.tri f' g) :
    ∃ e : X ≅ X', e.hom ≫ f' = f := by
  obtain ⟨_, a, t, _, ht⟩ := (C.id₂ _).coct k (j := f) (by simpa)
  have := t.iso₂ (isZero_zero _)
  exact ⟨asIso a, by simpa using ht.symm⟩

/-! ## Rotations -/

lemma tri.susp {j : Z ⟶ W} (h : C.tri f g) (k : C.tri g j) : C.susp X W :=
  C.susp' h k

lemma susp.tri (h : C.susp X Y) : C.tri (0 : X ⟶ 0) (0 : 0 ⟶ Y) := h

lemma susp.ext (h : C.susp X Y) : C.ext X 0 Y := h.tri.ext

lemma ext.susp (h : C.ext X Y Z) (hY : IsZero Y) : C.susp X Z := by
  obtain ⟨f, g, t⟩ := h
  exact t.of_iso (.refl _) (hY.iso (isZero_zero _)) (.refl _)
    ((isZero_zero _).eq_of_tgt _ _) (hY.eq_of_src _ _)

lemma susp.of_iso (h : C.susp X Y) (a : X ≅ X') (b : Y ≅ Y') : C.susp X' Y' :=
  h.tri.of_iso a (.refl _) b

lemma susp.iso (h : C.susp X Y) (h' : C.susp X Y') : Nonempty (Y ≅ Y') :=
  (h.tri.cone_iso h'.tri).nonempty

lemma susp.iso' (h : C.susp X Y) (h' : C.susp X' Y) : Nonempty (X ≅ X') :=
  (h.tri.fiber_iso h'.tri).nonempty

variable (C)

lemma exists_susp (X : C) : ∃ Y, C.susp X Y := by
  obtain ⟨_, _, t⟩ := C.cone (0 : X ⟶ 0)
  exact ⟨_, t.ext.susp (isZero_zero _)⟩

lemma exists_loop (X : C) : ∃ Y, C.susp Y X := by
  obtain ⟨_, _, t⟩ := C.fiber (0 : 0 ⟶ X)
  exact ⟨_, t.ext.susp (isZero_zero _)⟩

variable {C}

lemma tri.rot (h : C.tri f g) (s : C.susp X W) : ∃ f' : Z ⟶ W, C.tri g f' := by
  obtain ⟨_, j, t⟩ := C.cone g
  obtain ⟨e⟩ := (h.susp t).iso s
  exact ⟨j ≫ e.hom, t.of_iso (.refl _) (.refl _) e⟩

lemma tri.rot' (h : C.tri f g) (s : C.susp W Z) : ∃ g' : W ⟶ X, C.tri g' f := by
  obtain ⟨_, j, t⟩ := C.fiber f
  obtain ⟨e⟩ := (t.susp h).iso' s
  exact ⟨e.inv ≫ j, t.of_iso e (.refl _) (.refl _)⟩

lemma ext.rot (h : C.ext X Y Z) (s : C.susp X W) : C.ext Y Z W := by
  obtain ⟨_, _, t⟩ := h
  exact ⟨_, t.rot s⟩

lemma ext.rot' (h : C.ext X Y Z) (s : C.susp W Z) : C.ext W X Y := by
  obtain ⟨_, _, t⟩ := h
  obtain ⟨_, h⟩ := t.rot' s
  exact h.ext

lemma susp.ext_iff (hx : C.susp X X') (hy : C.susp Y Y') (hz : C.susp Z Z') :
    C.ext X' Y' Z' ↔ C.ext X Y Z :=
  ⟨fun h => ((h.rot' hz).rot' hy).rot' hx, fun h => ((h.rot hx).rot hy).rot hz⟩

lemma susp.isZero_iff (s : C.susp X Y) : IsZero Y ↔ IsZero X := by
  constructor
  · intro h
    obtain ⟨e⟩ := s.ext.iso₁ h
    exact (isZero_zero _).of_iso e
  · intro h
    obtain ⟨e⟩ := s.ext.iso₂ h
    exact (isZero_zero _).of_iso e.symm

/-! ## Weak exactness -/

lemma tri.desc (h : C.tri f g) {k : Y ⟶ W} (hk : f ≫ k = 0) :
    ∃ i : Z ⟶ W, g ≫ i = k := by
  obtain ⟨_, _, t⟩ := C.cone k
  obtain ⟨_, j, u⟩ := C.cone (0 : X ⟶ W)
  obtain ⟨a, _, _, ha, _⟩ := h.oct t (j := j) (by rwa [hk])
  obtain ⟨_, _, v⟩ := C.cone (0 : X ⟶ 0)
  obtain ⟨_, b, _, _, hb⟩ := v.oct (C.id₂ W) (j := j) (by simpa)
  exact ⟨a ≫ b, by rw [← Category.assoc, ← ha, Category.assoc, hb, Category.comp_id]⟩

lemma tri.lift (h : C.tri f g) {k : W ⟶ Y} (hk : k ≫ g = 0) :
    ∃ i : W ⟶ X, i ≫ f = k := by
  obtain ⟨_, _, t⟩ := C.fiber k
  obtain ⟨_, j, u⟩ := C.fiber (0 : W ⟶ Z)
  obtain ⟨_, b, _, _, hb⟩ := t.coct h (j := j) (by rwa [hk])
  obtain ⟨_, _, v⟩ := C.fiber (0 : 0 ⟶ Z)
  obtain ⟨a, _, _, ha, _⟩ := (C.id₁ W).coct v (j := j) (by simpa)
  exact ⟨a ≫ b, by rw [Category.assoc, ← hb, ← Category.assoc, ha, Category.id_comp]⟩

lemma tri.lift_zero (h : C.tri f g) (orth : ∀ i : W ⟶ X, i = 0)
    {k : W ⟶ Y} (hk : k ≫ g = 0) : k = 0 := by
  obtain ⟨i, rfl⟩ := h.lift hk
  rw [orth i, zero_comp]

lemma tri.desc_zero (h : C.tri f g) (orth : ∀ i : Z ⟶ W, i = 0)
    {k : Y ⟶ W} (hk : f ≫ k = 0) : k = 0 := by
  obtain ⟨i, rfl⟩ := h.desc hk
  rw [orth i, comp_zero]

lemma tri.lift_ext (h : C.tri f g) (orth : ∀ i : W ⟶ X, i = 0)
    {k k' : W ⟶ Y} (hk : k ≫ g = k' ≫ g) : k = k' :=
  sub_eq_zero.mp (h.lift_zero orth (by simp [Preadditive.sub_comp, hk]))

lemma tri.desc_ext (h : C.tri f g) (orth : ∀ i : Z ⟶ W, i = 0)
    {k k' : Y ⟶ W} (hk : f ≫ k = f ≫ k') : k = k' :=
  sub_eq_zero.mp (h.desc_zero orth (by simp [Preadditive.comp_sub, hk]))

lemma ext.left (h : C.ext X Y Z) (o : ∀ i : X ⟶ W, i = 0) (o' : ∀ i : Z ⟶ W, i = 0)
    (i : Y ⟶ W) : i = 0 := by
  obtain ⟨_, _, t⟩ := h
  exact t.desc_zero o' (o _)

lemma ext.right (h : C.ext X Y Z) (o : ∀ i : W ⟶ X, i = 0) (o' : ∀ i : W ⟶ Z, i = 0)
    (i : W ⟶ Y) : i = 0 := by
  obtain ⟨_, _, t⟩ := h
  exact t.lift_zero o (o' _)

lemma tri.iso₁_iff (h : C.tri f g) : IsIso f ↔ IsZero Z := by
  refine ⟨fun hf => ?_, h.iso₁⟩
  obtain ⟨e, _⟩ := h.cone_iso
    (show C.tri f (0 : Y ⟶ 0) from (C.id₁ X).of_iso (.refl _) (asIso f) (.refl _))
  exact (isZero_zero _).of_iso e

lemma tri.iso₂_iff (h : C.tri f g) : IsIso g ↔ IsZero X := by
  refine ⟨fun hg => ?_, h.iso₂⟩
  obtain ⟨e, _⟩ := h.fiber_iso
    (show C.tri (0 : 0 ⟶ Y) g from (C.id₂ Y).of_iso (.refl _) (.refl _) (asIso g))
  exact (isZero_zero _).of_iso e

/-! ## Opposite category -/

open Opposite

/-- The opposite category has the reverse triangles. -/
noncomputable def op (C : TriCat) : TriCat where
  Obj := Cᵒᵖ
  tri f g := C.tri g.unop f.unop
  comp' h := Quiver.Hom.unop_inj h.comp
  of_iso' a b c h h₁ h₂ := h.of_iso c.unop.symm b.unop.symm a.unop.symm
    (by
      simp only [Iso.symm_hom]
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact congr(($h₂).unop))
    (by
      simp only [Iso.symm_hom]
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact congr(($h₁).unop))
  iso₁' h hz := (isIso_unop_iff _).mp (h.iso₂ hz.unop)
  iso₂' h hz := (isIso_unop_iff _).mp (h.iso₁ hz.unop)
  cone f := by
    obtain ⟨Z, g, t⟩ := C.fiber f.unop
    exact ⟨Opposite.op Z, g.op, t⟩
  fiber g := by
    obtain ⟨X, f, t⟩ := C.cone g.unop
    exact ⟨Opposite.op X, f.op, t⟩
  susp' h k := (k.susp h).tri.of_iso (.refl _)
    ((isZero_zero _).iso (isZero_zero Cᵒᵖ).unop) (.refl _)
  oct' h k j := by
    obtain ⟨a, b, t, ha, hb⟩ := k.coct h j
    exact ⟨b.op, a.op, t, Quiver.Hom.unop_inj hb, Quiver.Hom.unop_inj ha⟩
  coct' h k j := by
    obtain ⟨a, b, t, ha, hb⟩ := k.oct h j
    exact ⟨b.op, a.op, t, Quiver.Hom.unop_inj hb, Quiver.Hom.unop_inj ha⟩
  split X Z := by
    obtain ⟨Y, f, g, r, s, t, hr, hs⟩ := C.split Z.unop X.unop
    exact ⟨Opposite.op Y, g.op, f.op, s.op, r.op, t, Quiver.Hom.unop_inj hs, Quiver.Hom.unop_inj hr⟩

lemma tri.op (h : C.tri f g) : C.op.tri g.op f.op := h

lemma ext.op (h : C.ext X Y Z) : C.op.ext (Opposite.op Z) (Opposite.op Y) (Opposite.op X) := by
  obtain ⟨_, _, t⟩ := h
  exact t.op.ext

lemma susp.op (h : C.susp X Y) : C.op.susp (Opposite.op Y) (Opposite.op X) :=
  h.ext.op.susp (isZero_zero _).op

/-! ## Split triangles -/

lemma tri.zero_iff (h : C.tri f g) :
    (f = 0 ↔ ∃ p : Z ⟶ Y, g ≫ p = 𝟙 Y) ∧ (g = 0 ↔ ∃ i : Y ⟶ X, i ≫ f = 𝟙 Y) := by
  refine ⟨⟨fun a => h.desc (by simp [a]), ?_⟩, ⟨fun a => h.lift (by simp [a]), ?_⟩⟩
  · rintro ⟨p, hp⟩
    simpa [hp] using h.comp_assoc p
  · rintro ⟨i, hi⟩
    rw [← Category.id_comp g, ← hi, Category.assoc, h.comp, comp_zero]

lemma tri.splits (h : C.tri f g) (hf : ∃ r : Y ⟶ X, f ≫ r = 𝟙 X) :
    ∃ s : Z ⟶ Y, s ≫ g = 𝟙 Z := by
  obtain ⟨Y', f', g', r', s', h', hr', hs'⟩ := C.split X Z
  obtain ⟨W, sw⟩ := C.exists_loop Z
  obtain ⟨k, hk⟩ := h.rot' sw
  obtain ⟨k', hk'⟩ := h'.rot' sw
  obtain rfl := hk.zero_iff.1.mpr hf
  obtain rfl := hk'.zero_iff.1.mpr ⟨_, hr'⟩
  obtain ⟨e, he⟩ := hk.cone_iso hk'
  have t : C.tri f (e.hom ≫ g') :=
    h'.of_iso (.refl _) e.symm (.refl _) (by simp [← he]) (by simp)
  obtain ⟨d, hd⟩ := t.cone_iso h
  refine ⟨d.inv ≫ s' ≫ e.inv, ?_⟩
  rw [← hd]
  simp [Category.assoc, reassoc_of% hs']

lemma tri.splits_iff (h : C.tri f g) :
    (∃ r : Y ⟶ X, f ≫ r = 𝟙 X) ↔ ∃ s : Z ⟶ Y, s ≫ g = 𝟙 Z := by
  refine ⟨h.splits, ?_⟩
  rintro ⟨s, hs⟩
  obtain ⟨r, hr⟩ := h.op.splits ⟨s.op, congr(($hs).op)⟩
  exact ⟨r.unop, congr(($hr).unop)⟩

/-- On three successive triangles, the fourth map is zero iff the first is zero. -/
lemma tri.shift_zero {i : Z ⟶ U} {j : U ⟶ V} (h : C.tri f g) (k : C.tri g i)
    (l : C.tri i j) : f = 0 ↔ j = 0 :=
  h.zero_iff.1.trans (k.splits_iff.trans l.zero_iff.2.symm)

lemma susp.hom_zero (sx : C.susp X X') (sy : C.susp Y Y') :
    (∀ i : X' ⟶ Y', i = 0) ↔ (∀ i : X ⟶ Y, i = 0) := by
  constructor
  · intro h f
    obtain ⟨_, _, t⟩ := C.cone f
    obtain ⟨_, k⟩ := t.rot sx
    obtain ⟨_, l⟩ := k.rot sy
    exact (t.shift_zero k l).mpr (h _)
  · intro h f
    obtain ⟨_, _, l⟩ := C.fiber f
    obtain ⟨_, k⟩ := l.rot' sy
    obtain ⟨_, t⟩ := k.rot' sx
    exact (t.shift_zero k l).mp (h _)

/-! ## Exact functors -/

variable {D : TriCat.{v}} {F : C ⥤ D}

lemma exact_id (C : TriCat) : Exact (𝟭 (C : Type _)) := by
  intro _ _ _ _ _ h
  exact h

lemma Exact.comp {E : TriCat.{w}} {G : D ⥤ E} (hf : Exact F) (hg : Exact G) :
    Exact (F ⋙ G) := by
  intro _ _ _ _ _ h
  exact hg (hf h)

lemma ext.map (h : C.ext X Y Z) (hf : Exact F) :
    D.ext (F.obj X) (F.obj Y) (F.obj Z) := by
  obtain ⟨_, _, t⟩ := h
  exact (hf t).ext

lemma Exact.of_iso {G : C ⥤ D} (hf : Exact F) (e : F ≅ G) : Exact G := by
  intro X Y Z f g h
  exact (hf h).of_iso (e.app X) (e.app Y) (e.app Z)
    (e.hom.naturality f) (e.hom.naturality g)

lemma Exact.isZero (hf : Exact F) (h : IsZero X) : IsZero (F.obj X) := by
  have h₀ : IsZero (F.obj 0) :=
    (hf (C.id₁ X)).iso₁_iff.mp (by infer_instance)
  exact h₀.of_iso (F.mapIso (h.iso (isZero_zero _)))

lemma Exact.map_zero (hf : Exact F) : F.map (0 : X ⟶ Y) = 0 := by
  have h := hf.isZero (isZero_zero _)
  rw [show (0 : X ⟶ Y) = (0 : X ⟶ 0) ≫ 0 by simp, F.map_comp]
  rw [h.eq_of_tgt (F.map (0 : X ⟶ 0)) 0, zero_comp]

lemma susp.map (h : C.susp X Y) (hf : Exact F) : D.susp (F.obj X) (F.obj Y) :=
  (h.ext.map hf).susp (hf.isZero (isZero_zero _))

lemma Exact.op (hf : Exact F) : Exact (C := C.op) (D := D.op) F.op := by
  intro X Y Z f g h
  exact hf (show C.tri g.unop f.unop from h)

end OAI.NumberTheory.Langlands.TriCat
