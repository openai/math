module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactBasic

/-!
# Exact categories and full subcategories

Probes restrict to any full subcategory. Such a subcategory is exact if
the ambient category is and the subcategory is closed under extensions
(and contains zero).

Also define the stronger `HasAllImages` situation used to represent our
concrete abelian categories, e.g. coherent modules. Here every map has
an admissible epi-admissible mono factorization. Together with binary
biproducts and zero this implies `IsExact`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C]


section

variable {B : Type} [SmallCategory B] [Preadditive B]

/-- Induced probes on a full subcategory. -/
@[implicit_reducible]
def inducedProbes (F : B ⥤ C) [F.Additive] [F.Full] [F.Faithful] : Probes B where
  Index := Probes.Index C
  probe i := F ⋙ probe i
  additive i := by infer_instance
  faithful h := F.map_injective (probe_ext h)
  lift f g mono range := by
    obtain ⟨t, ht⟩ := Probes.lift (F.map f) (F.map g) mono range
    exact ⟨F.preimage t, F.map_injective (by simp [ht])⟩
  descend f g epi kernel := by
    obtain ⟨t, ht⟩ := Probes.descend (F.map f) (F.map g) epi kernel
    exact ⟨F.preimage t, F.map_injective (by simp [ht])⟩

end

instance (P : ObjectProperty C) : Probes P.FullSubcategory :=
  inducedProbes P.ι

variable {D : Type} [SmallCategory D] [Preadditive D] [Probes D]

section
variable {P : ObjectProperty C} {X Y Z : P.FullSubcategory}

lemma ses_full_iff (f : X ⟶ Y) (g : Y ⟶ Z) : SES f g ↔ SES f.hom g.hom :=
  ⟨fun s => ⟨s.inj, s.surj, s.exact⟩, fun s => ⟨s.inj, s.surj, s.exact⟩⟩

lemma SES.base {f : X ⟶ Y} {g : Y ⟶ Z} (s : SES f g) : SES f.hom g.hom :=
  (ses_full_iff ..).mp s

lemma IsExactFn.full_ι (P : ObjectProperty C) : IsExactFn P.ι :=
  ⟨inferInstance, fun s => s.base⟩

lemma IsExactFn.lift {F : D ⥤ C} (h : IsExactFn F) (P : ObjectProperty C)
    (hP : ∀ X, P (F.obj X)) : IsExactFn (P.lift F hP) :=
  ⟨by have := h.add; infer_instance, fun s => (ses_full_iff ..).mpr (h.map s)⟩

lemma IsExactFn.ιOfLE {Q : ObjectProperty C} (h : P ≤ Q) :
    IsExactFn (ObjectProperty.ιOfLE h) :=
  (IsExactFn.full_ι P).lift _ (fun X => h _ X.property)

lemma AdMono.by_full {f : X ⟶ Y} {Z : C} {g : Y.obj ⟶ Z}
    (s : SES f.hom g) (h : P Z) : AdMono f :=
  ⟨⟨Z, h⟩, ⟨g⟩, (ses_full_iff ..).mpr s⟩

lemma AdEpi.by_full {g : X ⟶ Y} {Z : C} {f : Z ⟶ X.obj}
    (s : SES f g.hom) (h : P Z) : AdEpi g :=
  ⟨⟨Z, h⟩, ⟨f⟩, (ses_full_iff ..).mpr s⟩

lemma SplitExact.subcategory (h : SplitExact C) (P : ObjectProperty C) :
    SplitExact P.FullSubcategory := by
  intro _ _ _ _ _ s
  obtain ⟨t, ht⟩ := h s.base
  exact ⟨⟨t⟩, P.ι.map_injective ht⟩

omit [Probes C] in
lemma zero_full_iff : IsZero X ↔ IsZero X.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact (P.ι.map_injective).eq_iff.symm

end

/-- Closed under finite sums (all choices). -/
structure ClosedSums (P : ObjectProperty C) : Prop where
  zero {X : C} : IsZero X → P X
  sum {X Y Z : C} (b : BiprodData X Y Z) : P X → P Y → P Z

/-- Closed under admissible extensions and containing zero. -/
structure ClosedExt (P : ObjectProperty C) : Prop where
  zero {X : C} : IsZero X → P X
  middle {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} : SES f g → P X → P Z → P Y

/-- Closed under probe-subobjects and probe-quotients, and finite sums. -/
structure ClosedSQ (P : ObjectProperty C) : Prop extends ClosedSums P where
  sub {X Y : C} {f : X ⟶ Y} : Pmono f → P Y → P X
  quot {X Y : C} {f : X ⟶ Y} : Pepi f → P X → P Y


variable {P : ObjectProperty C} {X Y Z : C}

section
omit [Probes C]
open scoped ZeroObject

lemma ClosedSums.iso [HasZeroObject C] (h : ClosedSums P) (e : X ≅ Y) (hx : P X) :
    P Y :=
  h.sum ((BiprodData.ofIsZero X (isZero_zero C)).change e) hx (h.zero (isZero_zero _))

lemma ClosedSums.hasZero [HasZeroObject C] (h : ClosedSums P) :
    HasZeroObject P.FullSubcategory :=
  ⟨⟨⟨0, h.zero (isZero_zero _)⟩, zero_full_iff.mpr (isZero_zero _)⟩⟩

lemma ClosedSums.hasBiprod [HasBinaryBiproducts C] (h : ClosedSums P) :
    HasBinaryBiproducts P.FullSubcategory := by
  refine ⟨fun X Y => ?_⟩
  let b := BiprodData.std X.obj Y.obj
  let Z : P.FullSubcategory := ⟨_, h.sum b X.property Y.property⟩
  exact (show BiprodData X Y Z from .pull P.ι b).hasBinaryBiproduct

end

lemma ClosedExt.sums (h : ClosedExt P) : ClosedSums P :=
  ⟨@h.zero, fun b => h.middle b.ses⟩

/-! ## Composition Calculus -/

section
variable {f : X ⟶ Y} {g : Y ⟶ Z} {A B D' : C}

/-- Cokernels of composable admissible monomorphisms. -/
lemma SES.cok_comp {p : Y ⟶ A} {q : Z ⟶ D'} {r : Z ⟶ B}
    (s : SES f p) (t : SES g q) (u : SES (f ≫ g) r) :
    ∃ (v : A ⟶ B) (w : B ⟶ D'), p ≫ v = g ≫ r ∧ r ≫ w = q ∧ SES v w := by
  obtain ⟨v, hv⟩ := s.descend (g ≫ r) (by rw [← Category.assoc, u.comp_zero])
  obtain ⟨w, hw⟩ := u.descend q (by rw [Category.assoc, t.comp_zero, Limits.comp_zero])
  refine ⟨v, w, hv, hw, .mk' ?_ ?_ ?_ ?_⟩
  · rw [pmono_iff]
    intro i a e
    obtain ⟨y, rfl⟩ := s.surj i a
    obtain ⟨x, hx⟩ := u.fill ((pmap_sq hv.symm i y).trans e)
    rw [pmap_comp] at hx
    rw [← t.inj i hx, s.van]
  · exact Pepi.right (f := r) (hw.symm ▸ t.surj)
  · rw [← s.surj.cancel, ← Category.assoc, hv, Category.assoc, hw, t.comp_zero, Limits.comp_zero]
  · intro i b e
    obtain ⟨z, rfl⟩ := u.surj i b
    rw [← pmap_comp, hw] at e
    obtain ⟨y, rfl⟩ := t.fill e
    exact ⟨_, pmap_sq hv i y⟩

/-- Kernels of composable admissible epimorphisms. -/
lemma SES.ker_comp {p : A ⟶ X} {q : D' ⟶ Y} {r : B ⟶ X}
    (s : SES p f) (t : SES q g) (u : SES r (f ≫ g)) :
    ∃ (v : A ⟶ B) (w : B ⟶ D'), v ≫ r = p ∧ w ≫ q = r ≫ f ∧ SES v w := by
  obtain ⟨v, hv⟩ := u.lift p (by rw [← Category.assoc, s.comp_zero, zero_comp])
  obtain ⟨w, hw⟩ := t.lift (r ≫ f) (by rw [Category.assoc, u.comp_zero])
  refine ⟨v, w, hv, hw, .mk' ?_ ?_ ?_ ?_⟩
  · exact Pmono.left (g := r) (hv.symm ▸ s.inj)
  · intro i d
    obtain ⟨x, hx⟩ := s.surj i (pmap i q d)
    obtain ⟨b, rfl⟩ := u.fill (i := i) (y := x) (by rw [pmap_comp, hx, t.van])
    exact ⟨b, t.inj i ((pmap_sq hw i b).trans hx)⟩
  · rw [← t.inj.cancel, Category.assoc, hw, ← Category.assoc, hv, s.comp_zero, zero_comp]
  · intro i b e
    obtain ⟨a, ha⟩ := s.fill (y := pmap i r b) (by rw [← pmap_comp, ← hw, pmap_comp, e, map_zero])
    exact ⟨a, u.inj i (by rw [← pmap_comp, hv, ha])⟩

end

lemma ClosedExt.isExact [IsExact C] (h : ClosedExt P) :
    IsExact P.FullSubcategory where
  zero := h.sums.hasZero
  biprods := h.sums.hasBiprod
  comp_mono := by
    rintro _ _ _ _ _ ⟨A, _, s⟩ ⟨B, _, t⟩
    obtain ⟨_, _, u⟩ := s.base.adMono.comp t.base.adMono
    obtain ⟨_, _, -, -, v⟩ := s.base.cok_comp t.base u
    exact .by_full u (h.middle v A.property B.property)
  comp_epi := by
    rintro _ _ _ _ _ ⟨A, _, s⟩ ⟨B, _, t⟩
    obtain ⟨_, _, u⟩ := s.base.adEpi.comp t.base.adEpi
    obtain ⟨_, _, -, -, v⟩ := s.base.ker_comp t.base u
    exact .by_full u (h.middle v A.property B.property)

/-! ## Image factorization -/

/-- Every map factors as an admissible epi followed by an admissible mono. -/
class HasAllImages (C : Type) [SmallCategory C] [Preadditive C] [Probes C] : Prop where
  factor {X Y : C} (f : X ⟶ Y) :
    ∃ (I : C) (e : X ⟶ I) (m : I ⟶ Y), AdEpi e ∧ AdMono m ∧ e ≫ m = f

variable [HasAllImages C]

lemma Pmono.adMono {f : X ⟶ Y} (h : Pmono f) : AdMono f := by
  obtain ⟨_, e, m, he, ⟨_, _, hm⟩, rfl⟩ := HasAllImages.factor f
  have := isIso_of_probe h.left he.surj
  exact (hm.pre e).adMono

lemma Pepi.adEpi {f : X ⟶ Y} (h : Pepi f) : AdEpi f := by
  obtain ⟨_, e, m, ⟨_, _, he⟩, hm, rfl⟩ := HasAllImages.factor f
  have := isIso_of_probe hm.inj h.right
  exact (he.post m).adEpi

lemma HasAllImages.isExact (hzero : HasZeroObject C) (hsum : HasBinaryBiproducts C) :
    IsExact C where
  zero := hzero
  biprods := hsum
  comp_mono hf hg := (hf.inj.comp hg.inj).adMono
  comp_epi hf hg := (hf.surj.comp hg.surj).adEpi

lemma ClosedSQ.hasAllImages (h : ClosedSQ P) : HasAllImages P.FullSubcategory where
  factor {X Y} f := by
    obtain ⟨I, e, m, ⟨_, _, s⟩, ⟨_, _, t⟩, w⟩ := HasAllImages.factor f.hom
    exact ⟨⟨I, h.sub t.inj Y.property⟩, ⟨e⟩, ⟨m⟩,
      .by_full s (h.sub s.inj X.property), .by_full t (h.quot t.surj Y.property),
      P.ι.map_injective w⟩

lemma ClosedSQ.isExact [IsExact C] (h : ClosedSQ P) : IsExact P.FullSubcategory := by
  have := h.hasAllImages
  exact HasAllImages.isExact h.toClosedSums.hasZero h.toClosedSums.hasBiprod

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
