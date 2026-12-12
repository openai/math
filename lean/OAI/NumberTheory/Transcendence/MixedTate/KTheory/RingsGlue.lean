module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsPencil
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsLocalization
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-! # Gluing exact categories

For our homotopy calculation we need a version of coherent sheaves on the
projective line presented by a categorical pullback. Here we do the
abstract gluing for exact categories with all images, particularly:
when the overlap functor from one side is a localization, so is the
projection from the glued category to the opposite side.

Open `Glue` for instances.

In the second part we apply this to a concrete gluing along Laurent
polynomials, getting the inputs needed to run the K-theory argument.
Use `open Glue Line` there.

Organization of that application:

* `Coh R` is the gluing category: two modules on affine polynomial
  charts, with an iso after scalar extension to Laurent. (No need to
  identify gluing data with any other notion of coherent sheaf.) We
  use the first chart as the main one and the second as containing
  "infinity". To ease dévissage at infinity, X on the second chart is
  the Laurent polynomial T, and X on the first chart is its inverse.
* `loc_affine`: restriction to the main chart is a localization.
* `pencil`: on an increasing union of exact full subcategories indexed
  by twist j — see `level_union` — sections in twists j and j+1 are
  exact functors, and their extensions to the polynomial ring give a
  resolution of the first module by an explicit differential.
* `infinity_sections`: sections of a skyscraper at infinity recover
  its value.
* `projectNull_equiv`: projection from the kernel of the localization to
  modules on the second chart supported at infinity is an exact
  equivalence.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits CategoricalPullback

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Glue

variable {A B C : Type}
  [SmallCategory A] [SmallCategory B] [SmallCategory C]
  [Preadditive A] [Preadditive B] [Preadditive C]
  {F : A ⥤ C} {G : B ⥤ C} [F.Additive] [G.Additive]
  {X Y Z : F ⊡ G}

/-! ## Additive structure -/

section
local instance : Add (X ⟶ Y) := ⟨fun f g ↦ ⟨f.fst + g.fst, f.snd + g.snd, by simp⟩⟩
local instance : Neg (X ⟶ Y) := ⟨fun f ↦ ⟨-f.fst, -f.snd, by simp⟩⟩
local instance : Zero (X ⟶ Y) := ⟨⟨0, 0, by simp⟩⟩

scoped instance : Preadditive (F ⊡ G) where
  homGroup _ _ := {
    add_assoc f g h := hom_ext (add_assoc f.fst g.fst h.fst) (add_assoc f.snd g.snd h.snd)
    add_comm f g := hom_ext (add_comm f.fst g.fst) (add_comm f.snd g.snd)
    zero_add f := hom_ext (zero_add f.fst) (zero_add f.snd)
    add_zero f := hom_ext (add_zero f.fst) (add_zero f.snd)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel f := hom_ext (neg_add_cancel f.fst) (neg_add_cancel f.snd) }
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.fst g.fst h.fst)
    (Preadditive.add_comp _ _ _ f.snd g.snd h.snd)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.fst g.fst h.fst)
    (Preadditive.comp_add _ _ _ f.snd g.snd h.snd)

end

scoped instance : (π₁ F G).Additive where map_add := rfl
scoped instance : (π₂ F G).Additive where map_add := rfl

lemma isZero (h : IsZero X.fst) (k : IsZero X.snd) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  exact hom_ext (h.eq_of_src ..) (k.eq_of_src ..)

scoped instance [HasZeroObject A] [HasZeroObject B] : HasZeroObject (F ⊡ G) where
  zero :=
    let h := isZero_zero A
    let k := isZero_zero B
    ⟨⟨_, _, (F.map_isZero h).iso (G.map_isZero k)⟩, isZero h k⟩

scoped instance [HasBinaryBiproducts A] [HasBinaryBiproducts B] :
    HasBinaryBiproducts (F ⊡ G) where
  has_binary_biproduct X Y := by
    let l := BiprodData.std X.fst Y.fst
    let r := BiprodData.std X.snd Y.snd
    let s := l.push F
    let t := r.push G
    let i := X.iso.hom
    let j := Y.iso.hom
    let Z : F ⊡ G := ⟨_, _, s.mapIso t X.iso Y.iso⟩
    exact BiprodData.hasBinaryBiproduct (Z := Z) {
      inl := ⟨l.inl, r.inl, s.inl_map t i j⟩
      inr := ⟨l.inr, r.inr, s.inr_map t i j⟩
      fst := ⟨l.fst, r.fst, (s.map_fst t i j).symm⟩
      snd := ⟨l.snd, r.snd, (s.map_snd t i j).symm⟩
      inl_fst := hom_ext l.inl_fst r.inl_fst
      inl_snd := hom_ext l.inl_snd r.inl_snd
      inr_fst := hom_ext l.inr_fst r.inr_fst
      inr_snd := hom_ext l.inr_snd r.inr_snd
      total := hom_ext l.total r.total }

/-! ## Probes
Test via both components, plus probes of one image in the overlap.
This lets us install the probes without exactness hypotheses. -/

variable [Probes A] [Probes B] [Probes C]

scoped instance : Probes (F ⊡ G) where
  Index := Probes.Index A ⊕ Probes.Index B ⊕ Probes.Index C
  probe := Sum.elim (fun i ↦ π₁ F G ⋙ probe i) (Sum.elim
    (fun i ↦ π₂ F G ⋙ probe i)
    (fun i ↦ π₂ F G ⋙ G ⋙ probe i))
  additive := by
    rintro (i | i | i)
    all_goals dsimp; infer_instance
  faithful h := hom_ext
    (Probes.faithful (fun i ↦ h (.inl i)))
    (Probes.faithful (fun i ↦ h (.inr (.inl i))))
  lift f g inj range := by
    obtain ⟨l, hl⟩ := Probes.lift f.fst g.fst
      (fun i ↦ inj (.inl i)) (fun i ↦ range (.inl i))
    obtain ⟨r, hr⟩ := Probes.lift f.snd g.snd
      (fun i ↦ inj (.inr (.inl i))) (fun i ↦ range (.inr (.inl i)))
    have hi : Pmono (G.map f.snd) := fun i ↦ inj (.inr (.inr i))
    refine ⟨⟨l, r, ?_⟩, hom_ext hl hr⟩
    apply hi.cancel.mp
    rw [Category.assoc, ← f.w, ← Category.assoc, ← F.map_comp, hl, g.w, Category.assoc,
      ← G.map_comp, hr]
  descend f g sur kernel := by
    obtain ⟨l, hl⟩ := Probes.descend f.fst g.fst
      (fun i ↦ sur (.inl i)) (fun i ↦ kernel (.inl i))
    obtain ⟨r, hr⟩ := Probes.descend f.snd g.snd
      (fun i ↦ sur (.inr (.inl i))) (fun i ↦ kernel (.inr (.inl i)))
    have hi : Pepi (G.map f.snd) := fun i ↦ sur (.inr (.inr i))
    refine ⟨⟨l, r, ?_⟩, hom_ext hl hr⟩
    rw [← Iso.inv_comp_eq]
    apply hi.cancel.mp
    rw [f.w'_assoc, ← Category.assoc (F.map _), ← F.map_comp, hl, g.w,
      Iso.inv_hom_id_assoc, ← G.map_comp, hr]

lemma exact_fst : IsExactFn (π₁ F G) :=
  ⟨inferInstance, fun s ↦
    ⟨fun i ↦ s.inj (.inl i), fun i ↦ s.surj (.inl i), fun i ↦ s.exact (.inl i)⟩⟩

lemma exact_snd : IsExactFn (π₂ F G) :=
  ⟨inferInstance, fun s ↦
    ⟨fun i ↦ s.inj (.inr (.inl i)), fun i ↦ s.surj (.inr (.inl i)),
      fun i ↦ s.exact (.inr (.inl i))⟩⟩

lemma ses_iff (h : IsExactFn G) {f : X ⟶ Y} {g : Y ⟶ Z} :
    SES f g ↔ SES f.fst g.fst ∧ SES f.snd g.snd := by
  refine ⟨fun s ↦ ⟨exact_fst.map s, exact_snd.map s⟩, ?_⟩
  rintro ⟨a,b⟩
  have c := h.map b
  constructor
  · rintro (i | i | i)
    · exact a.inj i
    · exact b.inj i
    · exact c.inj i
  · rintro (i | i | i)
    · exact a.surj i
    · exact b.surj i
    · exact c.surj i
  · rintro (i | i | i)
    · exact a.exact i
    · exact b.exact i
    · exact c.exact i

/-! ## Image factorization -/

section
variable {L M N L' M' N' : C}
  {f : L ⟶ M} {g : M ⟶ N} {f' : L' ⟶ M'} {g' : M' ⟶ N'}

lemma compare_left (s : SES f g) (t : SES f' g')
    (u : M ≅ M') (v : N ≅ N') (h : g ≫ v.hom = u.hom ≫ g') :
    ∃ e : L ≅ L', f ≫ u.hom = e.hom ≫ f' := by
  obtain ⟨a, ha⟩ := t.lift (f ≫ u.hom)
    (by rw [Category.assoc, ← h, s.comp_zero_assoc, zero_comp])
  obtain ⟨b, hb⟩ := s.lift (f' ≫ u.inv) (by
    rw [← cancel_mono v.hom, Category.assoc, h]
    simp [t.comp_zero])
  exact ⟨⟨a, b, s.inj.cancel.mp (by simp [hb, reassoc_of% ha]),
    t.inj.cancel.mp (by simp [ha, reassoc_of% hb])⟩, ha.symm⟩

lemma compare_right (s : SES f g) (t : SES f' g')
    (u : L ≅ L') (v : M ≅ M') (h : f ≫ v.hom = u.hom ≫ f') :
    ∃ e : N ≅ N', g ≫ e.hom = v.hom ≫ g' := by
  obtain ⟨a, ha⟩ := s.descend (v.hom ≫ g')
    (by rw [← Category.assoc, h, Category.assoc, t.comp_zero, comp_zero])
  obtain ⟨b, hb⟩ := t.descend (v.inv ≫ g) (by
    rw [← cancel_epi u.hom, ← Category.assoc, ← h]
    simp [s.comp_zero])
  exact ⟨⟨a, b, s.surj.cancel.mp (by rw [← Category.assoc, ha, Category.assoc, hb]; simp),
    t.surj.cancel.mp (by rw [← Category.assoc, hb, Category.assoc, ha]; simp)⟩, ha⟩

lemma compare_image (hf : Pepi f) (hg : Pmono g) (hf' : Pepi f') (hg' : Pmono g')
    (u : L ≅ L') (v : N ≅ N') (h : (f ≫ g) ≫ v.hom = u.hom ≫ f' ≫ g') :
    ∃ e : M ≅ M', f ≫ e.hom = u.hom ≫ f' ∧ g ≫ v.hom = e.hom ≫ g' := by
  obtain ⟨a, ha⟩ := hg'.lift (g ≫ v.hom) (by
    intro i x
    obtain ⟨y, rfl⟩ := hf i x
    refine ⟨pmap i (u.hom ≫ f') y, ?_⟩
    rw [← pmap_comp, Category.assoc, ← h, Category.assoc, pmap_comp])
  have hfa : f ≫ a = u.hom ≫ f' :=
    hg'.cancel.mp (by rw [Category.assoc, ha, ← Category.assoc, h, Category.assoc])
  have : IsIso a :=
    isIso_of_probe (Pmono.left (g := g') (ha.symm ▸ hg.comp (.of_iso _)))
      (Pepi.right (f := f) (hfa.symm ▸ (Pepi.of_iso _).comp hf'))
  exact ⟨asIso a, hfa, ha.symm⟩

end

lemma adMono (h : IsExactFn F) (k : IsExactFn G) {f : X ⟶ Y}
    (hl : AdMono f.fst) (hr : AdMono f.snd) : AdMono f := by
  obtain ⟨Z, g, s⟩ := hl
  obtain ⟨Z', g', t⟩ := hr
  obtain ⟨e, he⟩ := compare_right (h.map s) (k.map t) X.iso Y.iso f.w
  exact ⟨⟨Z, Z', e⟩, ⟨g, g', he⟩, (ses_iff k).mpr ⟨s, t⟩⟩

lemma adEpi (h : IsExactFn F) (k : IsExactFn G) {f : X ⟶ Y}
    (hl : AdEpi f.fst) (hr : AdEpi f.snd) : AdEpi f := by
  obtain ⟨Z, g, s⟩ := hl
  obtain ⟨Z', g', t⟩ := hr
  obtain ⟨e, he⟩ := compare_left (h.map s) (k.map t) X.iso Y.iso f.w
  exact ⟨⟨Z, Z', e⟩, ⟨g, g', he⟩, (ses_iff k).mpr ⟨s, t⟩⟩

lemma hasAllImages [HasAllImages A] [HasAllImages B] (h : IsExactFn F) (k : IsExactFn G) :
    HasAllImages (F ⊡ G) where
  factor {X Y} f := by
    obtain ⟨I, p, m, hp, hm, hl⟩ := HasAllImages.factor f.fst
    obtain ⟨I', p', m', hp', hm', hr⟩ := HasAllImages.factor f.snd
    obtain ⟨e, ep, em⟩ := compare_image (hp.map h).surj (hm.map h).inj (hp'.map k).surj (hm'.map k).inj
      X.iso Y.iso (by rw [← F.map_comp, ← G.map_comp, hl, hr, f.w])
    exact ⟨⟨I, I', e⟩, ⟨p, p', ep⟩, ⟨m, m', em⟩,
      adEpi h k hp hp', adMono h k hm hm', hom_ext hl hr⟩

lemma isExact [IsExact A] [IsExact B] (h : IsExactFn F) (k : IsExactFn G) :
    IsExact (F ⊡ G) where
  zero := inferInstance
  biprods := inferInstance
  comp_mono hf hg := adMono h k
    ((hf.map exact_fst).comp (hg.map exact_fst))
    ((hf.map exact_snd).comp (hg.map exact_snd))
  comp_epi hf hg := adEpi h k
    ((hf.map exact_fst).comp (hg.map exact_fst))
    ((hf.map exact_snd).comp (hg.map exact_snd))

/-! ## Localization -/

section
omit [Preadditive B] [G.Additive] [Probes A] [Probes B] [Probes C]

/-- Right side of an object in the kernel belongs to the kernel of G. -/
lemma snd_mem (hX : Null (π₁ F G) X) : Null G X.snd :=
  (F.map_isZero hX).of_iso X.iso.symm

lemma tf (h : TF G X.snd) : TF (π₁ F G) X := by
  intro Y hY
  have := h _ (snd_mem hY)
  exact ⟨fun _ _ ↦ hom_ext ((show IsZero Y.fst from hY).eq_of_src ..) (Subsingleton.elim ..)⟩

end

lemma loc [HasZeroObject A] (h : IsExactFn F) (k : IsLoc G) :
    IsLoc (π₁ F G) where
  exact := exact_fst
  essSurj := by
    constructor
    intro L
    obtain ⟨R, ⟨e⟩⟩ := k.essSurj.mem_essImage (F.obj L)
    exact ⟨⟨L, R, e.symm⟩, ⟨Iso.refl L⟩⟩
  lift {X Y} f := by
    change X.fst ⟶ Y.fst at f
    obtain ⟨R, r, g, hr, hi, hg⟩ := k.lift (X.iso.inv ≫ F.map f ≫ Y.iso.hom)
    let e := X.iso ≪≫ (asIso (G.map r)).symm
    refine ⟨⟨X.fst, R, e⟩, ⟨𝟙 _, r, ?_⟩, ⟨f, g, ?_⟩,
      adMono h k.exact (.of_iso (𝟙 _)) hr, (inferInstance : IsIso (𝟙 X.fst)), (Category.id_comp f).symm⟩
    · simp [e]
    · simp [hg, e]
  free X := by
    obtain ⟨R, r, hr, hi, htf⟩ := k.free X.snd
    let e := X.iso ≪≫ (asIso (G.map r)).symm
    exact ⟨⟨X.fst, R, e⟩, ⟨𝟙 _, r, by simp [e]⟩,
      adMono h k.exact (.of_iso (𝟙 _)) hr, (inferInstance : IsIso (𝟙 X.fst)), tf htf⟩

variable (F G) in
@[implicit_reducible] def kerProject :
    (Null (π₁ F G)).FullSubcategory ⥤ (Null G).FullSubcategory :=
  (Null G).lift ((Null _).ι ⋙ π₂ F G) (fun x ↦ snd_mem x.property)

lemma kerProject_eqv [HasZeroObject A] (k : IsExactFn G) :
    IsExactEquiv (kerProject F G) where
  exact := ((IsExactFn.full_ι _).comp exact_snd).lift _ _
  reflect {x y z} {f g} s := by
    have : IsIso g.hom.fst := IsZero.isIso y.property z.property _
    exact (ses_full_iff ..).mpr ((ses_iff k).mpr ⟨.of_zero_left x.property _ _, s.base⟩)
  equiv := {
    faithful := ⟨by
      intro x y f g h
      apply (Null _).ι.map_injective
      exact hom_ext (IsZero.eq_of_src x.property ..)
        (congrArg (Null G).ι.map h)⟩
    full := ⟨by
      intro x y f
      exact ⟨⟨⟨0, f.hom, (F.map_isZero x.property).eq_of_src ..⟩⟩, rfl⟩⟩
    essSurj := ⟨by
      intro y
      have h := isZero_zero A
      exact ⟨⟨⟨_, y.obj, (F.map_isZero h).iso y.property⟩, h⟩, ⟨Iso.refl y⟩⟩⟩ }

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Glue

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Line

open Presented Glue Polynomial
open scoped Presented.Scalars LaurentPolynomial

/-! ## Polynomial and Laurent polynomial rings -/

variable (R : Type) [CommRing R]

abbrev poly : Presented R ⥤ Presented R[X] :=
  baseChange (algebraMap R R[X])

lemma exact_poly : IsExactFn (poly R) := isExactFn_baseChange

lemma origin : QuotientBy (Ideal.span {(X : R[X])}) constantCoeff :=
  ⟨constantCoeff_surjective, by
    ext; rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]; rfl⟩

abbrev skyscraper [IsNoetherianRing R] : Presented R ⥤ Presented R[X] :=
  (origin R).push

section
variable {R} [IsNoetherianRing R]

private lemma ses_quotient {S : Type} [CommRing S] {φ : R →+* S} {r : R}
    (q : QuotientBy (Ideal.span {r}) φ) (M : Presented R)
    (h : Function.Injective (scalar r M).lin) :
    SES (scalar r M) ((restrictUnit φ q.fp).app M) := by
  let e := (restrictEquiv φ q.fp (M.map φ)).symm
  refine ShortExact.ses ⟨h, e.surjective.comp (surjective_unit φ q.surj M), ?_⟩
  intro x
  change e (M.unit φ x) = 0 ↔ ∃ y, r • y = x
  rw [map_eq_zero_iff _ e.injective, ← LinearMap.mem_ker, ker_unit φ q.surj, q.ker,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

variable (R)

/-- Pencil at the origin, also used to identify a localization boundary. -/
lemma ses_X :
    ∃ p : poly R ⟶ skyscraper R,
      ∀ M, SES ((scalarNat X (poly R)).app M) (p.app M) := by
  have h : poly R ⋙ baseChange constantCoeff = 𝟭 _ := by
    rw [poly, ← baseChange_comp,
      show constantCoeff.comp (algebraMap R _) = RingHom.id R from RingHom.ext (by simp),
      baseChange_id]
  rw [← Functor.id_comp (skyscraper R), ← h, Functor.assoc]
  let η := Functor.whiskerLeft (poly R) (restrictUnit constantCoeff (origin R).fp)
  exact ⟨η,
    fun M ↦ ses_quotient (origin R) _ M.polynomial_X_injective⟩

/-- The underlying R-module of the skyscraper is the original one. -/
def skyEquiv (M : Presented R) : (skyscraper R).obj M ≃ₗ[R] M where
  toAddEquiv := restrictEquiv constantCoeff (origin R).fp M
  map_smul' r x := by
    rw [← IsScalarTower.algebraMap_smul R[X]]
    change restrictEquiv _ _ _ _ = _
    rw [restrictEquiv_smul]
    simp

lemma skyEquiv_nat {M N : Presented R} (f : M ⟶ N) (x : (skyscraper R).obj M) :
    skyEquiv R N (((skyscraper R).map f).lin x) = f.lin (skyEquiv R M x) :=
  restrictEquiv_map ..

end

section
variable {R} {S : Type} [CommRing S] [Algebra R S]

def chartMap (φ : R[X] →ₐ[R] S) (M : Presented R[X]) :
    M →ₗ[R] M.map φ.toRingHom where
  toFun := M.unit φ.toRingHom
  map_add' := map_add _
  map_smul' r m := by
    rw [← IsScalarTower.algebraMap_smul R[X], map_smulₛₗ, φ.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes, IsScalarTower.algebraMap_smul]
    rfl

lemma chart (φ : R[X] →ₐ[R] S) (u : Sˣ) (h : φ.toRingHom X = u)
    (loc : letI := φ.toRingHom.toAlgebra; IsLocalization.Away (X : R[X]) S)
    (M : Presented R[X]) : Chart u (chartMap φ M) := by
  let := φ.toRingHom.toAlgebra
  have : IsLocalization.Away (X : R[X]) S := loc
  constructor
  · intro m
    change M.unit φ.toRingHom _ = _
    rw [map_smulₛₗ, h]; rfl
  · intro e
    obtain ⟨⟨_, k, rfl⟩, m, hm⟩ := surj_unit_loc S (Submonoid.powers (X : R[X])) (X := M) e
    refine ⟨k, m, ?_⟩
    change φ.toRingHom (X^k) • e = chartMap φ M m at hm
    rw [map_pow, h] at hm
    exact hm.symm
  · intro m hm
    obtain ⟨⟨_, k, rfl⟩, he⟩ := of_unit_zero_loc S (Submonoid.powers (X : R[X])) (x := m) hm
    exact ⟨k, he⟩

lemma chart_comp {M : Presented R[X]} {E E' : Presented S} {a : M →ₗ[R] E} {u : Sˣ}
    (h : Chart u a) (f : E ⟶ E') [IsIso f] :
    Chart u ((f.lin.restrictScalars R).comp a) := by
  have b := (Presented.isIso_iff f).mp inferInstance
  constructor
  · intro m
    change f.lin (a _) = _
    rw [h.map, f.lin.map_smul_of_tower]
    rfl
  · intro e
    obtain ⟨d, rfl⟩ := b.2 e
    obtain ⟨k, m, hm⟩ := h.surj d
    exact ⟨k, m, by rw [← f.lin.map_smul_of_tower, ← hm]; rfl⟩
  · intro m hm
    exact h.ker m (b.1 (hm.trans (map_zero _).symm))

end

def negChart : R[X] →ₐ[R] R[T;T⁻¹] :=
  LaurentPolynomial.invert.toAlgHom.comp toLaurentAlg

lemma negChart_loc :
    letI := (negChart R).toRingHom.toAlgebra; IsLocalization.Away (X : R[X]) R[T;T⁻¹] :=
  (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers (X : R[X]))
    (LaurentPolynomial.invert (R := R)).toRingEquiv).mp inferInstance

def t : R[T;T⁻¹]ˣ :=
  (LaurentPolynomial.isUnit_T (-1)).unit

lemma negChart_X : (negChart R).toRingHom X = t R := by
  change LaurentPolynomial.invert (toLaurent X) = LaurentPolynomial.T (-1)
  rw [toLaurent_X, LaurentPolynomial.invert_T]

lemma posChart_X : toLaurent X = ((t R)⁻¹).val := by
  apply (t R).isUnit.mul_left_cancel
  rw [toLaurent_X, Units.mul_inv]
  change LaurentPolynomial.T _ * _ = _
  rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

abbrev left : Presented R[X] ⥤ Presented R[T;T⁻¹] :=
  baseChange (negChart R).toRingHom

abbrev right : Presented R[X] ⥤ Presented R[T;T⁻¹] :=
  baseChange toLaurent

lemma exact_right : IsExactFn (right R) :=
  isExactFn_loc _ (Submonoid.powers (X : R[X]))

lemma loc_right [IsNoetherianRing R] : IsLoc (right R) :=
  isLoc_baseChange _ (Submonoid.powers (X : R[X]))

lemma exact_left : IsExactFn (left R) := by
  let := (negChart R).toRingHom.toAlgebra
  have : IsLocalization.Away (X : R[X]) R[T;T⁻¹] := negChart_loc R
  exact isExactFn_loc _ (Submonoid.powers (X : R[X]))

/-! ## The gluing category -/

abbrev Coh := (left R) ⊡ (right R)

scoped instance : IsExact (Coh R) :=
  Glue.isExact (exact_left R) (exact_right R)

scoped instance [IsNoetherianRing R] : HasAllImages (Coh R) :=
  Glue.hasAllImages (exact_left R) (exact_right R)

abbrev affine : Coh R ⥤ Presented R[X] :=
  π₁ _ _

lemma exact_affine : IsExactFn (affine R) := Glue.exact_fst

lemma loc_affine [IsNoetherianRing R] : IsLoc (affine R) :=
  Glue.loc (exact_left R) (loc_right R)

variable {R}

@[implicit_reducible] def patch (M : Coh R) : Patch R (t R) where
  M := M.fst
  N := M.snd
  E := (right R).obj M.snd
  a := (M.iso.hom.lin.restrictScalars R).comp (chartMap (negChart R) _)
  b := chartMap toLaurentAlg _
  ha := chart_comp (chart _ _ (negChart_X R) (negChart_loc R) _) _
  hb := chart _ _ (posChart_X R) (by
    change @IsLocalization _ _ (Submonoid.powers (X : R[X])) _ _
      (algebraMap R[X] R[T;T⁻¹]).toAlgebra
    rw [toAlgebra_algebraMap]
    infer_instance) _

variable {M N : Coh R}

@[implicit_reducible] def patchMap (f : M ⟶ N) : Patch.Morph (patch M) (patch N) where
  l := f.fst
  r := f.snd
  g := (right R).map f.snd
  sq_l x := by
    let φ := (negChart R).toRingHom
    change N.iso.hom.lin (N.fst.unit φ _) =
      ((right R).map f.snd).lin (M.iso.hom.lin (M.fst.unit φ x))
    rw [lin_lin, ← f.w, ← lin_lin]
    change _ = N.iso.hom.lin ((mapHom φ f.fst).lin _)
    rw [mapHom_unit]
  sq_r x := by
    have h := mapHom_unit toLaurent f.snd x
    exact h.symm

variable (R)

def level (j : ℕ) : ObjectProperty (Coh R) :=
  fun M ↦ (patch M).Good j

lemma level_mono : Monotone (level R) :=
  fun _ _ h M ↦ (patch M).good_mono h

lemma level_union (M : Coh R) : ∃ j, level R j M :=
  (patch M).exists_good

lemma null_overlap {M : Coh R} (h : Null (affine R) M) :
    Subsingleton (patch M).E :=
  Presented.isZero_iff.mp (Glue.snd_mem h)

lemma null_le (j : ℕ) : Null (affine R) ≤ level R j := by
  intro M h e
  have := null_overlap R h
  exact ⟨0, Subsingleton.elim ..⟩

lemma level_closed (j : ℕ) : ClosedExt (level R j) where
  zero h := null_le R j _ ((exact_affine R).map_zero h)
  middle {_ _ _} {f g} s :=
    (patchMap f).good_middle (patchMap g) j (Glue.exact_fst.map s)
      (Glue.exact_snd.map s) ((exact_right R).map (Glue.exact_snd.map s))

scoped instance (j : ℕ) : IsExact (level R j).FullSubcategory :=
  (level_closed R j).isExact

variable [IsNoetherianRing R]

/-- Sections in a fixed positive twist (zero twist also allowed). -/
@[implicit_reducible] def sections (j : ℕ) : Coh R ⥤ Presented R where
  obj M := (patch M).sections j
  map f := (patchMap f).map j
  map_id M := (patchMap (𝟙 M)).map_id j rfl rfl
  map_comp f g := (patchMap f).map_comp (patchMap g) j (patchMap (f ≫ g)) rfl rfl

scoped instance (j : ℕ) : (sections R j).Additive where
  map_add {_ _} {f g} := (patchMap f).map_add j (patchMap g) (patchMap (f + g)) rfl rfl

lemma exact_sections {i j : ℕ} (h : i ≤ j) :
    IsExactFn ((level R i).ι ⋙ sections R j) where
  add := inferInstance
  map {x _ _} {f g} s :=
    (patchMap f.hom).ses_map (patchMap g.hom) j (Glue.exact_fst.map s.base)
      (Glue.exact_snd.map s.base) ((exact_right R).map (Glue.exact_snd.map s.base))
      (level_mono R h _ x.property)

def differential (j : ℕ) :
    sections R j ⋙ poly R ⟶ sections R (j+1) ⋙ poly R where
  app M := (patch M).diff j
  naturality _ _ f := (patchMap f).diff_natural j

def augment (j : ℕ) : sections R j ⋙ poly R ⟶ affine R where
  app M := (patch M).aug j
  naturality _ _ f := (patchMap f).aug_natural j

/-- The exact sequence on the first chart explaining polynomial
homotopy invariance. Natural on the full subcategory at level j. -/
lemma pencil (j : ℕ) (M : Coh R) (h : level R j M) :
    SES ((differential R j).app M) ((augment R (j+1)).app M) :=
  Patch.Good.pencil h

/-! ## Skyscrapers at infinity -/

omit [IsNoetherianRing R] in
lemma null_right :
    Null (right R) = supported (Ideal.span {(X : R[X])}) :=
  null_away R[T;T⁻¹] X

omit [IsNoetherianRing R] in
lemma annihilated_le_null :
    annihilated (Ideal.span {(X : R[X])}) ≤ Null (right R) := by
  rw [null_right]
  exact annihilated_le_supported _

abbrev skyToNull : Presented R ⥤ (Null (right R)).FullSubcategory :=
  (origin R).pushTo (annihilated_le_null R)

@[implicit_reducible] def infinity : Presented R ⥤ Coh R where
  obj M := ⟨free _ 0, (skyscraper R).obj M,
    ((left R).map_isZero free_isZero).iso ((skyToNull R).obj M).property⟩
  map f := ⟨𝟙 _, (skyscraper R).map f, ((left R).map_isZero free_isZero).eq_of_src ..⟩
  map_id M := hom_ext rfl ((skyscraper R).map_id M)
  map_comp f g := hom_ext (Category.id_comp _).symm ((skyscraper R).map_comp f g)

lemma mem_null (M : Presented R) : Null (affine R) ((infinity R).obj M) :=
  free_isZero

lemma exact_infinity : IsExactFn (infinity R) where
  add := ⟨fun {_ _} ↦ hom_ext (free_isZero.eq_of_src ..) ((skyscraper R).map_add ..)⟩
  map s := (Glue.ses_iff (exact_right R)).mpr
    ⟨.of_zero_left free_isZero _ (𝟙 _), (origin R).exact_push.map s⟩

def infinityNull : Presented R ⥤ (Null (affine R)).FullSubcategory :=
  (Null (affine R)).lift (infinity R) (mem_null R)

lemma exact_infinityNull : IsExactFn (infinityNull R) :=
  (exact_infinity R).lift _ _

omit [IsNoetherianRing R] in
abbrev projectNull :
    (Null (affine R)).FullSubcategory ⥤ (Null (right R)).FullSubcategory :=
  kerProject (left R) (right R)

omit [IsNoetherianRing R] in
lemma projectNull_equiv : IsExactEquiv (projectNull R) :=
  Glue.kerProject_eqv (exact_right R)

lemma infinityNull_project : infinityNull R ⋙ projectNull R = skyToNull R := rfl

lemma snd_bijective (j : ℕ) (M : Presented R) :
    Function.Bijective ((patch ((infinity R).obj M)).snd j) := by
  have h := mem_null R M
  have := null_overlap R h
  have : Subsingleton (patch ((infinity R).obj M)).M := Presented.isZero_iff.mp h
  exact Patch.snd_bijective ..

lemma infinity_sections (j : ℕ) :
    Nonempty (infinity R ⋙ sections R j ≅ 𝟭 (Presented R)) := by
  refine ⟨natIsoMk (fun M ↦
    ((patch ((infinity R).obj M)).identify j).trans
      ((LinearEquiv.ofBijective _ (snd_bijective R j M)).trans (skyEquiv R M))) ?_⟩
  intro M N f x
  have hm := congrArg ((patch ((infinity R).obj N)).snd j)
    ((patchMap ((infinity R).map f)).identify_map j x)
  rw [Patch.Morph.snd_act] at hm
  exact (congrArg (skyEquiv R N) hm).trans (skyEquiv_nat R f _)

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Line
