module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactSubcategory

/-!
# Exact categorical situations used in K calculations

These are hypotheses of resolution, localization, and dévissage.
-/

@[expose] public section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
variable {D : Type} [SmallCategory D] [Preadditive D] [Probes D]

/-- One-step resolution subcategory. -/
structure Resolves (P : ObjectProperty C) : Prop extends ClosedExt P where
  kernel {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} : SES f g → P Y → P Z → P X
  cover (X : C) : ∃ (A B : C) (f : A ⟶ B) (g : B ⟶ X), SES f g ∧ P A ∧ P B

/-- One-step dévissage subcategory: every object has a P-socle and is
filtered in length two, with augmentation quotients satisfying P. -/
structure Devissage (P : ObjectProperty C) : Prop extends ClosedSQ P where
  socle (X : C) : ∃ (A B : C) (f : A ⟶ X) (g : X ⟶ B), SES f g ∧ P A ∧ P B ∧
    ∀ ⦃Y : C⦄ (y : Y ⟶ X), P Y → y ≫ g = 0

/-- Objects killed by F. -/
def Null (F : C ⥤ D) : ObjectProperty C := fun X => IsZero (F.obj X)

/-- F-torsion-free. -/
def TF (F : C ⥤ D) : ObjectProperty C :=
  fun X => ∀ Y, Null F Y → Subsingleton (Y ⟶ X)

/-- A sufficient criterion for the localization sequence. -/
structure IsLoc (F : C ⥤ D) : Prop where
  exact : IsExactFn F
  essSurj : F.EssSurj
  lift {X Y : C} (f : F.obj X ⟶ F.obj Y) :
    ∃ (X' : C) (m : X' ⟶ X) (g : X' ⟶ Y),
      AdMono m ∧ IsIso (F.map m) ∧ F.map g = F.map m ≫ f
  free (X : C) : ∃ (X' : C) (m : X' ⟶ X), AdMono m ∧ IsIso (F.map m) ∧ TF F X'

/-- An equivalence respecting SES in both directions. -/
structure IsExactEquiv (F : C ⥤ D) : Prop where
  equiv : F.IsEquivalence
  exact : IsExactFn F
  reflect {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} : SES (F.map f) (F.map g) → SES f g

variable {F : C ⥤ D} {X Y Z : C}

lemma SES.isZero {f : X ⟶ Y} {g : Y ⟶ Z} (s : SES f g)
    (hx : IsZero X) (hz : IsZero Z) : IsZero Y := by
  have := s.isIso_snd hx
  exact hz.of_iso (asIso g)

lemma IsExactFn.map_zero (h : IsExactFn F) (hx : IsZero X) :
    IsZero (F.obj X) := by have := h.add; exact F.map_isZero hx

lemma IsExactFn.null_ext (h : IsExactFn F) : ClosedExt (Null F) where
  zero := h.map_zero
  middle s := (h.map s).isZero

lemma IsExactFn.null_sq [HasAllImages C] (h : IsExactFn F) :
    ClosedSQ (Null F) where
  toClosedSums := h.null_ext.sums
  sub m := (m.adMono.map h).inj.isZero
  quot e := (e.adEpi.map h).surj.isZero

lemma SES.null_iff_epi {f : X ⟶ Y} {g : Y ⟶ Z} (s : SES f g)
    (h : IsExactFn F) : Null F X ↔ IsIso (F.map g) :=
  ⟨(h.map s).isIso_snd, fun _ => (h.map s).isZero_left (.of_iso _)⟩

lemma SES.null_iff_mono {f : X ⟶ Y} {g : Y ⟶ Z} (s : SES f g)
    (h : IsExactFn F) : Null F Z ↔ IsIso (F.map f) :=
  ⟨(h.map s).isIso_fst, fun _ => (h.map s).isZero_right (.of_iso _)⟩

lemma TF.detect [HasAllImages C] (h : TF F Y) (hF : IsExactFn F)
    (f : X ⟶ Y) (hf : F.map f = 0) : f = 0 := by
  obtain ⟨I, e, m, he, hm, rfl⟩ := HasAllImages.factor f
  rw [Functor.map_comp] at hf
  have hi : Null F I := by
    rw [Null]
    rw [IsZero.iff_id_eq_zero, ← (hm.map hF).inj.cancel, ← (he.map hF).surj.cancel]
    simp [hf]
  have := h I hi
  rw [Subsingleton.elim m 0, comp_zero]

omit [Preadditive C] [Probes C] in
lemma SES.map_of_iso {G : C ⥤ D} {f : X ⟶ Y} {g : Y ⟶ Z}
    (s : SES (F.map f) (F.map g)) (e : F ≅ G) :
    SES (G.map f) (G.map g) :=
  s.of_iso _ _ _ (e.hom.naturality _) (e.hom.naturality _)

namespace IsExactEquiv

lemma id : IsExactEquiv (𝟭 C) := ⟨inferInstance, .id, fun s => s⟩

lemma comp {E : Type} [SmallCategory E] [Preadditive E] [Probes E]
    {G : D ⥤ E} (h : IsExactEquiv F) (h' : IsExactEquiv G) :
    IsExactEquiv (F ⋙ G) :=
  ⟨by have := h.equiv; have := h'.equiv; infer_instance, h.exact.comp h'.exact,
    fun s => h.reflect (h'.reflect s)⟩

lemma of_iso {G : C ⥤ D} (h : IsExactEquiv F) (e : F ≅ G) :
    IsExactEquiv G :=
  ⟨by have := h.equiv; exact Functor.isEquivalence_of_iso e, h.exact.of_iso e,
    fun s => h.reflect (s.map_of_iso e.symm)⟩

lemma inverse (e : C ≌ D) (h : IsExactEquiv e.functor) :
    IsExactEquiv e.inverse :=
  have t := id.of_iso e.counitIso.symm
  have := h.exact.add
  ⟨inferInstance, ⟨e.inverse_additive, fun s => h.reflect (t.exact.map s)⟩,
    fun s => t.reflect (h.exact.map s)⟩

lemma inv [F.IsEquivalence] (h : IsExactEquiv F) : IsExactEquiv F.inv :=
  inverse F.asEquivalence h

end IsExactEquiv

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
