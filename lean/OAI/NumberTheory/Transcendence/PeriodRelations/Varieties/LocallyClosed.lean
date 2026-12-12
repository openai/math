module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Locally closed subvarieties

Instance notation: use set-subtype syntax, not raw Subtype; `s : Set X`, use `↥s`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Varieties

variable {X Y Z W : Type} [Var X] [Var Y] [Var Z] [Var W]

theorem exists_supp_mem {t : Set (sch X)} (h : IsLocallyClosed t) (hne : t.Nonempty) :
    ∃ x, supp x ∈ t := by
  obtain ⟨x,hx⟩ := SFT.exists_ratPt_mem hne h
  obtain ⟨x,rfl⟩ := rat.surjective x
  exact ⟨x,hx⟩

theorem subset_of_supp {s t : Set (sch X)} (hs : IsLocallyClosed s) (ht : IsLocallyClosed t)
    (h : supp ⁻¹' s ⊆ supp ⁻¹' t) : s ⊆ t := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ht
  intro x hx
  constructor
  · by_contra hn
    obtain ⟨y,hy,hny⟩ := exists_supp_mem (hs.inter hu.isClosed_compl.isLocallyClosed) ⟨x,hx,hn⟩
    exact hny (h hy).1
  · by_contra hn
    obtain ⟨y,hy,hny⟩ := exists_supp_mem (hs.inter hv.isOpen_compl.isLocallyClosed) ⟨x,hx,hn⟩
    exact hny (h hy).2

theorem eq_of_supp {s t : Set (sch X)} (hs : IsLocallyClosed s) (ht : IsLocallyClosed t)
    (h : supp ⁻¹' s = supp ⁻¹' t) : s = t :=
  Set.Subset.antisymm (subset_of_supp hs ht h.subset) (subset_of_supp ht hs h.symm.subset)

/-- The uniquely determined locally closed set upstairs. -/
def locus (s : Set X) [h : ZLoc s] : Set (sch X) := h.exists_lc.choose

theorem lc_locus (s : Set X) [h : ZLoc s] : IsLocallyClosed (locus s) :=
  h.exists_lc.choose_spec.1

@[simp] theorem preimage_locus (s : Set X) [h : ZLoc s] : supp ⁻¹' locus s = s :=
  h.exists_lc.choose_spec.2

@[simp] theorem supp_mem_locus (s : Set X) [ZLoc s] (x : X) : supp x ∈ locus s ↔ x ∈ s :=
  Set.ext_iff.mp (preimage_locus s) x

theorem ZOpen.isOpen {s : Set X} [ZLoc s] (h : ZOpen s) : IsOpen (locus s) := by
  obtain ⟨_,h,e⟩ := h
  exact eq_of_supp h.isLocallyClosed (lc_locus s) (e.trans (preimage_locus s).symm) ▸ h

theorem ZClosed.isClosed {s : Set X} [ZLoc s] (h : ZClosed s) : IsClosed (locus s) := by
  obtain ⟨_,h,e⟩ := h
  exact eq_of_supp h.isLocallyClosed (lc_locus s) (e.trans (preimage_locus s).symm) ▸ h

section Immersion

variable {A B C : Scheme.{0}}

theorem iso_of_immersion_range [AlgebraicGeometry.IsReduced C]
    (i : A ⟶ C) [IsImmersion i] (h : Set.range i = Set.univ) : IsIso i := by
  have : IsClosedImmersion i := ⟨⟨i.isEmbedding, h.symm ▸ isClosed_univ⟩⟩
  have : Surjective i := ⟨Set.range_eq_univ.mp h⟩
  exact isIso_of_isClosedImmersion_of_surjective i

theorem openImmersion_of_isOpen_range [AlgebraicGeometry.IsReduced C]
    (i : A ⟶ C) [IsImmersion i] (h : IsOpen (Set.range i)) : IsOpenImmersion i := by
  let U : C.Opens := ⟨_,h⟩
  have hu : Set.range i = Set.range U.ι := by simp [U]
  let f := IsOpenImmersion.lift U.ι i hu.subset
  have hf : f ≫ U.ι = i := IsOpenImmersion.lift_fac ..
  have : IsImmersion (f ≫ U.ι) := hf.symm ▸ inferInstanceAs (IsImmersion i)
  have : IsImmersion f := .of_comp f U.ι
  have : IsIso f := by
    apply iso_of_immersion_range
    rw [Set.range_eq_univ]
    intro x
    obtain ⟨y,hy⟩ := hu.symm.subset (Set.mem_range_self x)
    exact ⟨y, U.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hf, hy])⟩
  rw [← hf]
  infer_instance

theorem lift_of_range_subset [AlgebraicGeometry.IsReduced A]
    (f : A ⟶ C) (i : B ⟶ C) [IsImmersion i] (h : Set.range f ⊆ Set.range i) :
    ∃ g : A ⟶ B, g ≫ i = f := by
  have : IsIso (pullback.fst f i) := iso_of_immersion_range _ (by
    rw [Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall fun x => h (Set.mem_range_self x))
  exact ⟨inv (pullback.fst f i) ≫ pullback.snd f i, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

end Immersion

section Embedding

namespace RegHom

theorem supp_mem_range (f : RegHom X Y) (y : Y) : supp y ∈ Set.range f.hom ↔ y ∈ Set.range f := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (f.arrow.ratPt_mem_range _).mpr h
    obtain ⟨x,rfl⟩ := rat.surjective x
    exact ⟨x, rat.injective ((f.arrow_rat x).symm.trans hx)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_, f.hom_supp x⟩

theorem preimage_range (f : RegHom X Y) : supp ⁻¹' Set.range f.hom = Set.range f :=
  Set.ext f.supp_mem_range

variable (i : RegHom X Y) [IsImmersion i.hom]

theorem zloc_range : ZLoc (Set.range i) :=
  ⟨⟨_, i.hom.isLocallyClosed_range, i.preimage_range⟩⟩

theorem injective : Function.Injective i := fun _ _ h =>
  supp_injective (i.hom.isEmbedding.injective (by rw [hom_supp, hom_supp, h]))

theorem range_hom_eq {s : Set Y} [ZLoc s] (h : Set.range i = s) : Set.range i.hom = locus s :=
  eq_of_supp i.hom.isLocallyClosed_range (lc_locus s)
    (by rw [preimage_range, preimage_locus, h])

theorem closedImmersion (h : ZClosed (Set.range i)) : IsClosedImmersion i.hom := by
  have := h.loc
  exact ⟨⟨i.hom.isEmbedding, by rw [i.range_hom_eq rfl]; exact h.isClosed⟩⟩

theorem openImmersion (h : ZOpen (Set.range i)) : IsOpenImmersion i.hom := by
  have := h.loc
  exact openImmersion_of_isOpen_range _ (by rw [i.range_hom_eq rfl]; exact h.isOpen)

theorem range_hom_subset (f : RegHom Z Y) (h : Set.range f ⊆ Set.range i) :
    Set.range f.hom ⊆ Set.range i.hom := by
  rw [Set.range_subset_iff]
  have e := subset_of_supp (isOpen_univ.isLocallyClosed)
    (i.hom.isLocallyClosed_range.preimage f.hom.continuous)
    (by
      intro z _
      rw [Set.mem_preimage, Set.mem_preimage, hom_supp, supp_mem_range]
      exact h (Set.mem_range_self z))
  exact fun z => e (Set.mem_univ z)

theorem exists_lift (f : RegHom Z Y) (h : Set.range f ⊆ Set.range i) :
    ∃ g, i.comp g = f := by
  obtain ⟨g,hg⟩ := lift_of_range_subset f.hom i.hom (i.range_hom_subset f h)
  refine ⟨ofArrow ⟨g, by rw [← i.over, ← Category.assoc, hg, f.over]⟩, hom_injective ?_⟩
  rw [comp_hom, ofArrow_hom]
  exact hg

theorem regular_of_comp {f : Z → X} (h : Regular (fun z => i (f z))) : Regular f := by
  obtain ⟨g,hg⟩ := i.exists_lift ⟨_,h⟩ (Set.range_subset_iff.mpr fun z => Set.mem_range_self _)
  exact g.regular.congr fun _ => i.injective (DFunLike.congr_fun hg _)

end RegHom

theorem ZOpen.range (f : RegHom X Y) [IsOpenImmersion f.hom] : ZOpen (Set.range f) :=
  ⟨_, f.hom.isOpenEmbedding.isOpen_range, f.preimage_range⟩

theorem ZClosed.range (f : RegHom X Y) [IsProper f.hom] : ZClosed (Set.range f) :=
  ⟨_, f.hom.isClosedMap.isClosed_range, f.preimage_range⟩

end Embedding

section Subvariety

open TopologicalSpace

/-- A locally closed subset of the model has a reduced subscheme structure. -/
private theorem exists_subscheme (X : Type) [Var X] (t : Set (sch X)) (ht : IsLocallyClosed t) :
    ∃ (A : SchFT qbar) (_ : IsQuasiProjective A.π) (_ : AlgebraicGeometry.IsReduced A.X)
      (i : A ⟶ model X), IsImmersion i.hom ∧ Set.range i.hom = t := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ht
  let U : (sch X).Opens := ⟨u, hu⟩
  let V : Closeds U.toScheme := ⟨_, hv.preimage U.ι.continuous⟩
  let I := Scheme.IdealSheafData.vanishingIdeal V
  let i := I.subschemeι ≫ U.ι
  have : IsLocallyNoetherian (sch X) := LocallyOfFiniteType.isLocallyNoetherian (model X).π
  have : QuasiCompact U.ι := by infer_instance
  have : IsQuasiProjective i := .of_isImmersion i
  have : IsSFT i := {}
  refine ⟨⟨_, i ≫ (model X).π⟩, ?_, ?_, ⟨i,rfl⟩, show IsImmersion i from inferInstance, ?_⟩
  · change IsQuasiProjective (i ≫ _); infer_instance
  · change AlgebraicGeometry.IsReduced I.subscheme; infer_instance
  · change Set.range (U.ι ∘ I.subschemeι) = _
    rw [Set.range_comp, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change _ '' (_ ⁻¹' v) = u ∩ v
    rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_comm]
    rfl

theorem exists_subvariety (s : Set X) [ZLoc s] :
    ∃ (_ : Var ↥s) (h : Regular (Subtype.val : s → X)), IsImmersion h.hom := by
  obtain ⟨A,hA,rA,i,hi,hr⟩ := exists_subscheme X (locus s) (lc_locus s)
  let f (x : A.ratPt) := rat.symm (i.pt x)
  have hf (x) : rat (f x) = i.pt x := rat.apply_symm_apply _
  have hs (x) : f x ∈ s := by
    rw [← supp_mem_locus, ← hr]
    unfold supp
    rw [hf]
    exact ⟨x.val.support, rfl⟩
  let e : A.ratPt ≃ s := Equiv.ofBijective (fun x => ⟨f x, hs x⟩) ⟨by
      intro x y h
      have eq : i.pt x = i.pt y := by rw [← hf, ← hf, show f x = f y from congrArg Subtype.val h]
      exact A.support_injective (i.hom.isEmbedding.injective (congrArg (fun z => z.val.support) eq)),
    by
      rintro ⟨x,hx⟩
      rw [← supp_mem_locus, ← hr] at hx
      obtain ⟨y,hy⟩ := (i.ratPt_mem_range _).mpr hx
      exact ⟨y, Subtype.ext (rat.injective ((hf y).trans hy))⟩⟩
  let : Var ↥s := ⟨A,e.symm⟩
  have hi' (x : s) : i.pt (rat x) = rat x.val := by
    rw [← hf]
    exact congrArg (fun y : s => rat y.val) (e.apply_symm_apply x)
  have h : Regular (Subtype.val : s → X) := ⟨i, hi'⟩

  refine ⟨inferInstance, h, ?_⟩
  unfold Regular.hom
  rw [h.arrow_eq i hi']
  exact hi

instance (priority := low) instVarSub (s : Set X) [ZLoc s] : Var ↥s :=
  (exists_subvariety s).choose

variable (s : Set X) [ZLoc s]

@[fun_prop] theorem Regular.val : Regular (Subtype.val : s → X) :=
  (exists_subvariety s).choose_spec.choose

def RegHom.val : RegHom s X := ⟨_, Regular.val s⟩

@[simp] theorem RegHom.val_apply (x : s) : val s x = x.val := rfl

instance : IsImmersion (RegHom.val s).hom := (exists_subvariety s).choose_spec.choose_spec

@[simp] theorem RegHom.range_val : Set.range (val s) = s := Subtype.range_val

@[simp] theorem RegHom.range_val_hom : Set.range (val s).hom = locus s :=
  (val s).range_hom_eq (range_val s)

variable {s}

theorem ZOpen.val (h : ZOpen s) : IsOpenImmersion (RegHom.val s).hom :=
  (RegHom.val s).openImmersion (by rwa [RegHom.range_val])

theorem ZClosed.val (h : ZClosed s) : IsClosedImmersion (RegHom.val s).hom :=
  (RegHom.val s).closedImmersion (by rwa [RegHom.range_val])

theorem Regular.of_val {f : Y → s} (h : Regular (fun y => (f y).val)) : Regular f :=
  (RegHom.val s).regular_of_comp h

@[fun_prop] theorem Regular.subtype_mk {f : Y → X} (hf : Regular f) (h : ∀ y, f y ∈ s) :
    Regular (fun y => (⟨f y, h y⟩ : s)) :=
  .of_val hf

def RegHom.codRestrict (f : RegHom Y X) (s : Set X) [ZLoc s] (h : ∀ y, f y ∈ s) :
    RegHom Y s := ⟨_, f.regular.subtype_mk h⟩

@[simp] theorem RegHom.codRestrict_apply (f : RegHom Y X) (h : ∀ y, f y ∈ s) (y : Y) :
    f.codRestrict s h y = ⟨f y, h y⟩ := rfl

@[simp] theorem RegHom.val_comp_codRestrict (f : RegHom Y X) (h : ∀ y, f y ∈ s) :
    (val s).comp (f.codRestrict s h) = f := rfl

end Subvariety

section

variable {s : Set X}

theorem ZOpen.image (h : ZOpen s) (f : RegHom X Y) [IsOpenImmersion f.hom] : ZOpen (f '' s) := by
  have := h.loc
  have := h.val
  let g := f.comp (RegHom.val s)
  have : IsOpenImmersion g.hom := by unfold g; rw [RegHom.comp_hom]; infer_instance
  rw [← RegHom.range_val s, ← Set.range_comp]
  exact .range g

theorem ZClosed.image (h : ZClosed s) (f : RegHom X Y) [IsProper f.hom] : ZClosed (f '' s) := by
  have := h.loc
  have := h.val
  let g := f.comp (RegHom.val s)
  have : IsProper g.hom := by unfold g; rw [RegHom.comp_hom]; infer_instance
  rw [← RegHom.range_val s, ← Set.range_comp]
  exact .range g

theorem ZLoc.image (h : ZLoc s) (f : RegHom X Y) [IsImmersion f.hom] : ZLoc (f '' s) := by
  let g := f.comp (RegHom.val s)
  have : IsImmersion g.hom := by unfold g; rw [RegHom.comp_hom]; infer_instance
  rw [← RegHom.range_val s, ← Set.range_comp]
  exact g.zloc_range

end

section Glue

private theorem overlap (i : RegHom X Z) (j : RegHom Y Z) [IsOpenImmersion j.hom]
    (f : RegHom X W) (g : RegHom Y W) (h : ∀ x y, i x = j y → f x = g y) :
    pullback.fst i.hom j.hom ≫ f.hom = pullback.snd i.hom j.hom ≫ g.hom := by
  let A : SchFT qbar := ⟨_, pullback.fst i.hom j.hom ≫ (model X).π⟩
  let a : A ⟶ model X := ⟨pullback.fst .., rfl⟩
  let b : A ⟶ model Y := ⟨pullback.snd .., by
    rw [← j.over, ← pullback.condition_assoc, i.over]⟩
  have : AlgebraicGeometry.IsReduced A.X :=
    isReduced_of_isOpenImmersion (pullback.fst i.hom j.hom)
  have e : a ≫ i.arrow = b ≫ j.arrow := SFT.Hom.ext pullback.condition
  suffices a ≫ f.arrow = b ≫ g.arrow from congrArg SFT.Hom.hom this
  apply SFT.Hom.ext_ratPt
  intro z
  obtain ⟨x,hx⟩ := rat.surjective (a.pt z)
  obtain ⟨y,hy⟩ := rat.surjective (b.pt z)
  rw [SFT.pt_comp, SFT.pt_comp, ← hx, ← hy, f.arrow_rat, g.arrow_rat]
  apply congrArg rat
  apply h
  apply rat.injective
  rw [← i.arrow_rat, ← j.arrow_rat, hx, hy, ← SFT.pt_comp, e, SFT.pt_comp]

variable {ι : Type*} {U : ι → Type} [∀ i, Var (U i)] (v : ∀ i, RegHom (U i) X)
variable [∀ i, IsOpenImmersion (v i).hom]

theorem exists_of_cover (h : ∀ x, ∃ i, x ∈ Set.range (v i)) (x : sch X) :
    ∃ i y, (v i).hom y = x := by
  suffices x ∈ ⋃ i, Set.range (v i).hom from Set.mem_iUnion.mp this
  refine subset_of_supp isOpen_univ.isLocallyClosed
    (isOpen_iUnion (fun i => (v i).hom.isOpenEmbedding.isOpen_range)).isLocallyClosed
    (fun x _ => ?_) (Set.mem_univ x)
  obtain ⟨i,hi⟩ := h x
  exact Set.mem_iUnion.mpr ⟨i, ((v i).supp_mem_range _).mpr hi⟩

theorem Regular.of_cover (h : ∀ x, ∃ i, x ∈ Set.range (v i)) {f : X → Y}
    (hf : ∀ i, Regular (fun x => f (v i x))) : Regular f := by
  let g (i) : RegHom (U i) Y := ⟨_, hf i⟩
  let V : (sch X).OpenCover := .mkOfCovers ι _ (fun i => (v i).hom) (exists_of_cover v h)
  let F : sch X ⟶ sch Y := V.glueMorphisms (fun i : ι => (g i).hom)
    (fun (i j : ι) => overlap (v i) (v j) (g i) (g j) (fun _ _ e => congrArg f e))
  have eq (i) : (v i).hom ≫ F = (g i).hom := V.ι_glueMorphisms _ _ i

  let F' : model X ⟶ model Y := ⟨F, V.hom_ext _ _ (by
    intro i
    change ι at i
    change (v i).hom ≫ _ = (v i).hom ≫ _
    rw [← Category.assoc, eq, RegHom.over, RegHom.over])⟩
  refine ⟨F', fun x => ?_⟩
  obtain ⟨i,x,rfl⟩ := h x
  have e : (v i).arrow ≫ F' = (g i).arrow := SFT.Hom.ext (eq i)
  rw [← (v i).arrow_rat, ← SFT.pt_comp, e, RegHom.arrow_rat]
  rfl

theorem Regular.of_iUnion (s : ι → Set X) [∀ i, ZLoc (s i)] (hs : ∀ i, ZOpen (s i))
    (h : ∀ x, ∃ i, x ∈ s i) {f : X → Y}
    (hf : ∀ i, Regular (fun x : s i => f x)) : Regular f := by
  have := fun i => (hs i).val
  exact .of_cover (fun i => RegHom.val (s i)) (by simp_rw [RegHom.range_val]; exact h) hf

end Glue

theorem Regular.of_locally {f : X → Y}
    (h : ∀ x, ∃ (s : Set X) (_ : ZLoc s), ZOpen s ∧ x ∈ s ∧ Regular (fun y : s => f y)) :
    Regular f := by
  choose s hs ho hx hf using h
  exact .of_iUnion s ho (fun x => ⟨x,hx x⟩) hf

theorem Regular.of_isEmpty [IsEmpty X] (f : X → Y) : Regular f :=
  .of_locally fun x => isEmptyElim x

section Restriction

instance {s t : Set X} [hs : ZLoc s] [ht : ZLoc t] : ZLoc (s ∩ t) := hs.inter ht

instance : ZLoc (Set.univ : Set X) := ZOpen.univ.loc
instance : ZLoc (∅ : Set X) := ZOpen.empty.loc

namespace RegEquiv

variable (e : RegEquiv X Y)
variable (s : Set X) (t : Set Y) [ZLoc s] [ZLoc t] (h : ∀ x, x ∈ s ↔ e x ∈ t)

def subtype (h : ∀ x, x ∈ s ↔ e x ∈ t) : RegEquiv s t where
  toEquiv := e.toEquiv.subtypeEquiv h
  regular' := .of_val (e.regular.comp (.val s))
  regular_inv' := .of_val (e.symm.regular.comp (.val t))

@[simp] theorem subtype_val (x : s) : (e.subtype s t h x).val = e x := rfl
@[simp] theorem subtype_symm_val (y : t) : ((e.subtype s t h).symm y).val = e.symm y := rfl

def univ (X : Type) [Var X] : RegEquiv ↥(Set.univ : Set X) X where
  toEquiv := Equiv.Set.univ X
  regular' := .val _
  regular_inv' := .of_val .id

@[simp] theorem univ_apply (x : (Set.univ : Set X)) : univ X x = x := rfl
@[simp] theorem univ_symm_val (x : X) : ((univ X).symm x).val = x := rfl

end RegEquiv

namespace RegHom

variable (i : RegHom X Y) [IsImmersion i.hom]

instance {s : Set Y} [ZLoc s] (h : ∀ x, i x ∈ s) : IsImmersion (i.codRestrict s h).hom := by
  have : IsImmersion ((i.codRestrict s h).hom ≫ (val s).hom) := by
    rw [← comp_hom, val_comp_codRestrict]; infer_instance
  exact .of_comp _ (val s).hom

def equivOfSurjective (h : Function.Surjective i) : RegEquiv X Y :=
  let e := Equiv.ofBijective i ⟨i.injective,h⟩
  ⟨e, i.regular, i.regular_of_comp (Regular.id.congr fun y => (e.apply_symm_apply y).symm)⟩

@[simp] theorem equivOfSurjective_apply (h : Function.Surjective i) (x : X) :
    i.equivOfSurjective h x = i x := rfl

def equivRange (s : Set Y) [ZLoc s] (h : Set.range i = s) : RegEquiv X s :=
  (i.codRestrict s (fun x => h.subset (Set.mem_range_self x))).equivOfSurjective (fun y => by
    obtain ⟨x,hx⟩ := h.symm.subset y.property
    exact ⟨x, Subtype.ext hx⟩)

@[simp] theorem equivRange_val (s : Set Y) [ZLoc s] (h : Set.range i = s) (x : X) :
    (i.equivRange s h x).val = i x := rfl

end RegHom

end Restriction

end OAI.NumberTheory.Transcendence.PeriodRelations.Varieties
