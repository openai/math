module

public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-!
# Reduced locally closed subschemes

* `Locus` of an SFT object: a locally closed set, considered with
  reduced subscheme structure (`sub`, `imm`).
* Functoriality in set inclusions (`incl`), and more generally for
  lifts of maps (`restrictLocus`).
* Products, especially with smooth factors (`box`, `boxIso`)
  and horizontal slices with a chosen section (`boxSlice`, `sliceClosed`).

Also several general API points: `IsImmersion.liftReduced`, `range_prodMap`, etc.

Work over a locally noetherian base throughout to avoid worrying
about quasi-compactness.
-/

@[expose] public section
noncomputable section

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace
universe u

section lift

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y)

lemma IsImmersion.iso_of_full_range [IsImmersion f] [IsReduced Y]
    (h : Set.range f = Set.univ) : IsIso f :=
  have : IsClosedImmersion f :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [h]; exact isClosed_univ)
  have : Surjective f := ⟨Set.range_eq_univ.mp h⟩
  isIso_of_isClosedImmersion_of_surjective f

lemma IsImmersion.isOpen_of_open_range [IsImmersion f] [IsReduced Y]
    (h : IsOpen (Set.range f)) : IsOpenImmersion f := by
  let U : Y.Opens := ⟨_, h⟩
  have hU : Set.range f = Set.range U.ι := (U.range_ι).symm
  let k := IsOpenImmersion.lift U.ι f hU.subset
  have e : k ≫ U.ι = f := IsOpenImmersion.lift_fac ..
  have : IsImmersion k := (IsImmersion.comp_iff k U.ι).mp (e.symm ▸ inferInstance)
  have : IsIso k := IsImmersion.iso_of_full_range _ (by
    apply Set.range_eq_univ.mpr
    intro x
    obtain ⟨a, ha⟩ := hU.symm.subset (Set.mem_range_self x)
    exact ⟨a, U.ι.isEmbedding.injective (by rwa [← Scheme.Hom.comp_apply, e])⟩)
  rw [← e]
  infer_instance

open Limits in
lemma IsImmersion.exists_lift_reduced [IsImmersion f] [IsReduced Z]
    (h : Set.range g ⊆ Set.range f) : ∃ k, k ≫ f = g := by
  have : IsIso (pullback.fst g f) := IsImmersion.iso_of_full_range _ (by
    rw [Scheme.Pullback.range_fst, Set.preimage_eq_univ_iff]
    exact h)
  exact ⟨inv (pullback.fst g f) ≫ pullback.snd g f, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

def IsImmersion.liftReduced [IsImmersion f] [IsReduced Z]
    (h : Set.range g ⊆ Set.range f) : Z ⟶ X :=
  (exists_lift_reduced _ _ h).choose

@[reassoc]
lemma IsImmersion.liftReduced_fac [IsImmersion f] [IsReduced Z]
    (h : Set.range g ⊆ Set.range f) :
    liftReduced f g h ≫ f = g :=
  (exists_lift_reduced _ _ h).choose_spec

end lift

namespace SFT

variable {S : Scheme.{u}} {X Y Z : SFT S}

/-- A locally closed subset of an SFT scheme (with reduced subscheme structure, see `sub`). -/
structure Locus (X : SFT S) where
  carrier : Set X.X
  isLocallyClosed : IsLocallyClosed carrier

namespace Locus

instance : SetLike X.Locus X.X where
  coe := carrier
  coe_injective := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases h; rfl

variable {A B : X.Locus} {x : X.X}

@[ext] lemma ext (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

instance : PartialOrder X.Locus := .ofSetLike _ _

lemma le_def : A ≤ B ↔ ∀ ⦃x⦄, x ∈ A → x ∈ B := Iff.rfl

instance : SemilatticeInf X.Locus where
  inf a b := ⟨a ∩ b, a.isLocallyClosed.inter b.isLocallyClosed⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  le_inf _ _ _ h k _ hx := ⟨h hx, k hx⟩

instance : BoundedOrder X.Locus where
  top := ⟨Set.univ, isOpen_univ.isLocallyClosed⟩
  le_top _ _ _ := trivial
  bot := ⟨∅, isOpen_empty.isLocallyClosed⟩
  bot_le _ _ := False.elim

@[simp] lemma mem_top (x : X.X) : x ∈ (⊤ : X.Locus) := trivial
@[simp] lemma notMem_bot (x : X.X) : x ∉ (⊥ : X.Locus) := id
@[simp] lemma mem_inf : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

@[simp] lemma coe_top : ((⊤ : X.Locus) : Set X.X) = Set.univ := rfl
@[simp] lemma coe_bot : ((⊥ : X.Locus) : Set X.X) = ∅ := rfl
@[simp] lemma coe_inf (A B : X.Locus) : (↑(A ⊓ B) : Set X.X) = (A : Set X.X) ∩ B := rfl

variable (X) in
def opens (U : X.X.Opens) : X.Locus := ⟨U, U.isOpen.isLocallyClosed⟩

variable (X) in
def closed (Z : Closeds X.X) : X.Locus := ⟨Z, Z.isClosed.isLocallyClosed⟩

@[simp] lemma coe_opens (U : X.X.Opens) : (opens X U : Set X.X) = U := rfl
@[simp] lemma coe_closed (Z : Closeds X.X) : (closed X Z : Set X.X) = Z := rfl

@[simp] lemma mem_opens {U : X.X.Opens} : x ∈ opens X U ↔ x ∈ U := Iff.rfl
@[simp] lemma mem_closed {Z : Closeds X.X} : x ∈ closed X Z ↔ x ∈ Z := Iff.rfl

@[simp] lemma opens_top : opens X ⊤ = ⊤ := rfl
@[simp] lemma closed_top : closed X ⊤ = ⊤ := rfl
@[simp] lemma opens_bot : opens X ⊥ = ⊥ := rfl
@[simp] lemma closed_bot : closed X ⊥ = ⊥ := rfl

lemma opens_inf (U V : X.X.Opens) :
    opens X (U ⊓ V) = opens X U ⊓ opens X V := rfl
lemma closed_inf (Z W : Closeds X.X) :
    closed X (Z ⊓ W) = closed X Z ⊓ closed X W := rfl

def pull (f : X ⟶ Y) (A : Y.Locus) : X.Locus :=
  ⟨_, A.isLocallyClosed.preimage f.hom.continuous⟩

@[simp] lemma mem_pull {f : X ⟶ Y} {A : Y.Locus} :
    x ∈ A.pull f ↔ f.hom x ∈ A := Iff.rfl

@[simp] lemma coe_pull (f : X ⟶ Y) (A : Y.Locus) :
    (A.pull f : Set X.X) = f.hom ⁻¹' A := rfl

@[simp] lemma pull_id (A : X.Locus) : A.pull (𝟙 X) = A := rfl

lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (A : Z.Locus) :
    A.pull (f ≫ g) = (A.pull g).pull f := rfl

lemma pull_mono (f : X ⟶ Y) : Monotone (pull f) :=
  fun _ _ h _ hx => h hx

@[simp] lemma pull_top (f : X ⟶ Y) : pull f ⊤ = ⊤ := rfl
@[simp] lemma pull_bot (f : X ⟶ Y) : pull f ⊥ = ⊥ := rfl

lemma pull_inf (f : X ⟶ Y) (A B : Y.Locus) :
    (A ⊓ B).pull f = A.pull f ⊓ B.pull f := rfl

lemma pull_opens (f : X ⟶ Y) (U : Y.X.Opens) :
    (opens Y U).pull f = opens X (f.hom ⁻¹ᵁ U) := rfl

lemma pull_closed (f : X ⟶ Y) (Z : Closeds Y.X) :
    (closed Y Z).pull f = closed X (Z.preimage f.hom.continuous) := rfl

section image
variable (f : X ⟶ Y) [IsImmersion f.hom]

def image (A : X.Locus) : Y.Locus :=
  ⟨f.hom '' A, A.isLocallyClosed.image f.hom.isEmbedding.isInducing
    f.hom.isLocallyClosed_range⟩

@[simp] lemma coe_image (A : X.Locus) : (A.image f : Set Y.X) = f.hom '' A := rfl

lemma image_le_iff {A : X.Locus} {B : Y.Locus} :
    A.image f ≤ B ↔ A ≤ B.pull f := Set.image_subset_iff

@[simp] lemma pull_image (A : X.Locus) : (A.image f).pull f = A :=
  SetLike.coe_injective (Set.preimage_image_eq _ f.hom.isEmbedding.injective)

lemma image_pull (A : Y.Locus) :
    (A.pull f).image f = image f ⊤ ⊓ A := by
  apply SetLike.coe_injective
  simp [Set.image_preimage_eq_inter_range, Set.inter_comm]

end image

variable [IsLocallyNoetherian S]

open Scheme.IdealSheafData in
lemma exists_sub (A : X.Locus) :
    ∃ (Z : SFT S) (f : Z ⟶ X), IsImmersion f.hom ∧ IsReduced Z.X ∧ Set.range f.hom = A := by
  let U : X.X.Opens := ⟨coborder A, A.isLocallyClosed.isOpen_coborder⟩
  let C : Closeds (X.openSub U).X :=
    ⟨U.ι ⁻¹' A, isClosed_preimage_val_coborder⟩
  refine ⟨_, (X.openSub U).closedImm (vanishingIdeal C) ≫ X.openImm U, ?_, ?_, ?_⟩
  · rw [comp_hom]
    infer_instance
  · exact inferInstanceAs (IsReduced (vanishingIdeal C).subscheme)
  · rw [comp_hom, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      closedImm_hom, range_subschemeι, coe_support_vanishingIdeal]
    exact Set.image_preimage_eq_of_subset (by rw [openImm_hom, U.range_ι]; exact subset_coborder)

def sub (A : X.Locus) : SFT S := A.exists_sub.choose
def imm (A : X.Locus) : A.sub ⟶ X := A.exists_sub.choose_spec.choose

instance (A : X.Locus) : IsImmersion A.imm.hom :=
  A.exists_sub.choose_spec.choose_spec.1

instance (A : X.Locus) : IsReduced A.sub.X :=
  A.exists_sub.choose_spec.choose_spec.2.1

@[simp] lemma range_imm (A : X.Locus) : Set.range A.imm.hom = A :=
  A.exists_sub.choose_spec.choose_spec.2.2

instance (A : X.Locus) : Mono A.imm :=
  (forget S).mono_of_mono_map (inferInstanceAs (Mono A.imm.hom))

@[simp] lemma mem_imm (A : X.Locus) (x : A.sub.X) : A.imm.hom x ∈ A :=
  A.range_imm.subset (Set.mem_range_self x)

instance [IsReduced X.X] : IsIso ((⊤ : X.Locus).imm) :=
  have : IsIso ((⊤ : X.Locus).imm.hom) := IsImmersion.iso_of_full_range _ (range_imm ⊤)
  isIso_of_hom _

instance : IsEmpty (⊥ : X.Locus).sub.X :=
  ⟨fun x => (⊥ : X.Locus).mem_imm x⟩

section lift
variable (B : Y.Locus) (f : X ⟶ Y) [IsReduced X.X]
  (h : ∀ x, f.hom x ∈ B)

def lift : X ⟶ B.sub := by
  have hr : Set.range f.hom ⊆ Set.range B.imm.hom := by
    rw [range_imm]
    rintro _ ⟨x, rfl⟩
    exact h x
  exact ⟨IsImmersion.liftReduced _ _ hr, by
    rw [← B.imm.over, IsImmersion.liftReduced_fac_assoc, f.over]⟩

@[reassoc (attr := simp)]
lemma lift_imm : B.lift f h ≫ B.imm = f := by
  apply Hom.ext
  simp [lift, IsImmersion.liftReduced_fac]

lemma range_lift : Set.range (B.lift f h).hom = B.imm.hom ⁻¹' Set.range f.hom := by
  conv_rhs => enter [2, 1]; rw [← lift_imm B f h]
  rw [comp_hom, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.preimage_image_eq _ B.imm.hom.isEmbedding.injective]

instance [IsImmersion f.hom] : IsImmersion (B.lift f h).hom :=
  (IsImmersion.comp_iff _ B.imm.hom).mp (by rw [← comp_hom, lift_imm]; infer_instance)

end lift

def incl (h : A ≤ B) : A.sub ⟶ B.sub :=
  B.lift A.imm (fun x => h (A.mem_imm x))

@[reassoc (attr := simp)]
lemma incl_imm (h : A ≤ B) : incl h ≫ B.imm = A.imm :=
  B.lift_imm _ _

lemma range_incl (h : A ≤ B) :
    Set.range (incl h).hom = B.imm.hom ⁻¹' A := by
  rw [incl, range_lift, range_imm]

instance (h : A ≤ B) : IsImmersion (incl h).hom := by
  unfold incl
  infer_instance

instance (h : A ≤ B) : Mono (incl h) := mono_of_mono_fac (incl_imm h)

@[simp] lemma incl_self (A : X.Locus) : incl (le_refl A) = 𝟙 _ := by
  rw [← cancel_mono A.imm, incl_imm, Category.id_comp]

@[reassoc (attr := simp)]
lemma incl_incl {C : X.Locus} (h : A ≤ B) (k : B ≤ C) :
    incl h ≫ incl k = incl (h.trans k) := by
  rw [← cancel_mono C.imm, Category.assoc, incl_imm, incl_imm, incl_imm]

lemma isOpen_incl (U : X.X.Opens) (e : A = B ⊓ opens X U) (h : A ≤ B) :
    IsOpenImmersion (incl h).hom := by
  apply IsImmersion.isOpen_of_open_range
  rw [range_incl, e, coe_inf, Set.preimage_inter]
  have hb : B.imm.hom ⁻¹' B = Set.univ := Set.eq_univ_of_forall B.mem_imm
  rw [hb, Set.univ_inter]
  exact U.isOpen.preimage B.imm.hom.continuous

lemma isClosed_incl (C : Closeds X.X) (e : A = B ⊓ closed X C) (h : A ≤ B) :
    IsClosedImmersion (incl h).hom := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [range_incl, e, coe_inf, Set.preimage_inter]
  have hb : B.imm.hom ⁻¹' B = Set.univ := Set.eq_univ_of_forall B.mem_imm
  rw [hb, Set.univ_inter]
  exact C.isClosed.preimage B.imm.hom.continuous

end Locus

namespace Hom

variable [IsLocallyNoetherian S]

section

variable (f : X ⟶ Y) (A : X.Locus) (B : Y.Locus) (h : A ≤ B.pull f)

def restrictLocus : A.sub ⟶ B.sub :=
  B.lift (A.imm ≫ f) (fun x => h (A.mem_imm x))

@[reassoc (attr := simp)]
lemma restrictLocus_imm :
    f.restrictLocus A B h ≫ B.imm = A.imm ≫ f :=
  B.lift_imm ..

lemma range_restrictLocus :
    Set.range (f.restrictLocus A B h).hom = B.imm.hom ⁻¹' (f.hom '' A) := by
  erw [restrictLocus, B.range_lift, comp_hom, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, A.range_imm]

set_option backward.isDefEq.respectTransparency false in
instance [IsImmersion f.hom] : IsImmersion (f.restrictLocus A B h).hom := by
  have : IsImmersion (A.imm ≫ f).hom := (comp_hom _ _).symm ▸ inferInstance
  unfold restrictLocus
  infer_instance

lemma restrictLocus_incl {B' : Y.Locus} (k : B ≤ B') :
    f.restrictLocus A B h ≫ Locus.incl k =
      f.restrictLocus A B' (h.trans (Locus.pull_mono f k)) := by
  rw [← cancel_mono B'.imm]
  simp

end

lemma incl_restrictLocus (f : X ⟶ Y) {A A' : X.Locus} (B : Y.Locus)
    (h : A ≤ A') (k : A' ≤ B.pull f) :
    Locus.incl h ≫ f.restrictLocus A' B k = f.restrictLocus A B (h.trans k) := by
  rw [← cancel_mono B.imm]
  simp

lemma restrictLocus_incl_comm (f : X ⟶ Y) {A A' : X.Locus} {B B' : Y.Locus}
    (h : A ≤ A') (k : B ≤ B') (g : A ≤ B.pull f) (g' : A' ≤ B'.pull f) :
    Locus.incl h ≫ f.restrictLocus A' B' g' = f.restrictLocus A B g ≫ Locus.incl k := by
  rw [incl_restrictLocus, restrictLocus_incl]

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma restrictLocus_id (A B : X.Locus) (h : A ≤ B) :
    restrictLocus (𝟙 X) A B h = Locus.incl h := by
  rw [← cancel_mono B.imm]
  simp

lemma restrictLocus_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : X.Locus) (B : Y.Locus) (C : Z.Locus)
    (h : A ≤ B.pull f) (k : B ≤ C.pull g) :
    f.restrictLocus A B h ≫ g.restrictLocus B C k =
      restrictLocus (f ≫ g) A C (h.trans (Locus.pull_mono f k)) := by
  rw [← cancel_mono C.imm]
  simp

section pull
variable (f : X ⟶ Y) (B : Y.Locus)

lemma range_restrictLocus_pull :
    Set.range (f.restrictLocus (B.pull f) B le_rfl).hom =
      B.imm.hom ⁻¹' Set.range f.hom := by
  rw [range_restrictLocus, Locus.coe_pull, Set.image_preimage_eq_inter_range,
    Set.preimage_inter]
  have hb : B.imm.hom ⁻¹' B = Set.univ := Set.eq_univ_of_forall B.mem_imm
  rw [hb, Set.univ_inter]

variable [IsImmersion f.hom]

lemma iso_restrictLocus_pull (h : (B : Set Y.X) ⊆ Set.range f.hom) :
    IsIso (f.restrictLocus (B.pull f) B le_rfl) := by
  have : IsIso (f.restrictLocus (B.pull f) B le_rfl).hom := by
    apply IsImmersion.iso_of_full_range
    rw [range_restrictLocus_pull, Set.preimage_eq_univ_iff, B.range_imm]
    exact h
  exact isIso_of_hom _

lemma isOpen_restrictLocus_pull (U : Y.X.Opens)
    (h : (B : Set Y.X) ∩ Set.range f.hom = (B : Set Y.X) ∩ (U : Set Y.X)) :
    IsOpenImmersion (f.restrictLocus (B.pull f) B le_rfl).hom := by
  apply IsImmersion.isOpen_of_open_range
  rw [range_restrictLocus, Locus.coe_pull, Set.image_preimage_eq_inter_range, h,
    Set.preimage_inter]
  have hb : B.imm.hom ⁻¹' B = Set.univ := Set.eq_univ_of_forall B.mem_imm
  rw [hb, Set.univ_inter]
  exact U.isOpen.preimage B.imm.hom.continuous

end pull

end Hom

/-! ## Products -/

variable {W : SFT S}

set_option backward.isDefEq.respectTransparency.types false in
lemma isImmersion_prodMap (f : X ⟶ Y) (g : Z ⟶ W)
    [IsImmersion f.hom] [IsImmersion g.hom] :
    IsImmersion (prodMap f g).hom :=
  prodMap_property (@IsImmersion) _ _ ‹_› ‹_›

lemma prodMap_hom_pb (f : X ⟶ Y) (g : Z ⟶ W) :
    (prodMap f g).hom =
      Limits.pullback.map X.π Z.π Y.π W.π f.hom g.hom (𝟙 _) (by simp) (by simp) := by
  apply (prod_pb Y W).hom_ext
  · rw [prodMap_fst_hom]
    exact (Limits.pullback.lift_fst ..).symm
  · rw [prodMap_snd_hom]
    exact (Limits.pullback.lift_snd ..).symm

lemma range_prodMap (f : X ⟶ Y) (g : Z ⟶ W) :
    Set.range (prodMap f g).hom =
      (fst _ _).hom ⁻¹' Set.range f.hom ∩ (snd _ _).hom ⁻¹' Set.range g.hom := by
  rw [prodMap_hom_pb]
  exact Scheme.Pullback.range_map X.π Z.π Y.π W.π f.hom g.hom (𝟙 _) (by simp) (by simp)

lemma prod_reduced_of_smooth (X Y : SFT S) [IsReduced X.X] [Smooth Y.π] :
    IsReduced (X.prod Y).X :=
  have : Smooth (fst X Y).hom :=
    MorphismProperty.of_isPullback (prod_pb X Y).flip ‹_›
  Smooth.isReduced (fst X Y).hom

namespace Locus

def box (A : X.Locus) (B : Y.Locus) : (X.prod Y).Locus :=
  A.pull (fst X Y) ⊓ B.pull (snd X Y)

@[simp] lemma mem_box {A : X.Locus} {B : Y.Locus} {x : (X.prod Y).X} :
    x ∈ box A B ↔ (fst _ _).hom x ∈ A ∧ (snd _ _).hom x ∈ B := Iff.rfl

lemma box_mono {A A' : X.Locus} {B B' : Y.Locus} (h : A ≤ A') (k : B ≤ B') :
    box A B ≤ box A' B' :=
  inf_le_inf (pull_mono _ h) (pull_mono _ k)

lemma pull_box_prodMap (f : X ⟶ Y) (g : Z ⟶ W) (A : Y.Locus) (B : W.Locus) :
    (A.box B).pull (prodMap f g) = (A.pull f).box (B.pull g) := by
  unfold box
  rw [pull_inf, ← pull_comp, ← pull_comp, prodMap_fst, prodMap_snd]
  rfl

variable [IsLocallyNoetherian S]

section identify

variable (A : X.Locus) (f : Y ⟶ X) [IsImmersion f.hom] [IsReduced Y.X]
  (e : Set.range f.hom = A)

/-- If an immersion from a reduced scheme has range exactly the locus,
it presents its reduced scheme structure. -/
def identify : Y ≅ A.sub :=
  let g := A.lift f (fun x => e.subset (Set.mem_range_self x))
  have : IsIso g.hom := IsImmersion.iso_of_full_range _ (by
    rw [range_lift, e, Set.preimage_eq_univ_iff, range_imm])
  @asIso _ _ _ _ g (isIso_of_hom _)

@[reassoc (attr := simp)]
lemma identify_imm : (A.identify f e).hom ≫ A.imm = f :=
  A.lift_imm _ (fun x => e.subset (Set.mem_range_self x))

end identify

section box

variable (A : X.Locus) (B : Y.Locus) [Smooth B.sub.π]

/-- Compatibility with products (case of smooth right-hand factor). -/
def boxIso : A.sub.prod B.sub ≅ (A.box B).sub :=
  have : IsReduced (A.sub.prod B.sub).X := prod_reduced_of_smooth ..
  have : IsImmersion (prodMap A.imm B.imm).hom := isImmersion_prodMap ..
  (A.box B).identify (prodMap A.imm B.imm)
    (by rw [range_prodMap, range_imm, range_imm]; rfl)

@[reassoc (attr := simp)]
lemma boxIso_imm : (A.boxIso B).hom ≫ (A.box B).imm = prodMap A.imm B.imm := by
  simp [boxIso]

lemma boxIso_nat {C : X.Locus} {D : Y.Locus} [Smooth D.sub.π]
    (h : A ≤ C) (k : B ≤ D) :
    prodMap (incl h) (incl k) ≫ (C.boxIso D).hom =
      (A.boxIso B).hom ≫ incl (box_mono h k) := by
  rw [← cancel_mono (C.box D).imm]
  simp [← prodMap_comp]

lemma boxIso_nat_map (f : X ⟶ W) (g : Y ⟶ Z) (C : W.Locus) (D : Z.Locus)
    [Smooth D.sub.π] (h : A ≤ C.pull f) (k : B ≤ D.pull g)
    (l : A.box B ≤ (C.box D).pull (prodMap f g)) :
    prodMap (f.restrictLocus A C h) (g.restrictLocus B D k) ≫ (C.boxIso D).hom =
      (A.boxIso B).hom ≫ (prodMap f g).restrictLocus _ _ l := by
  rw [← cancel_mono (C.box D).imm]
  simp [← prodMap_comp]

end box

section opens

instance isOpen_imm [IsReduced X.X] (U : X.X.Opens) :
    IsOpenImmersion (opens X U).imm.hom :=
  IsImmersion.isOpen_of_open_range _ (by rw [range_imm]; exact U.isOpen)

lemma smooth_opens (U : X.X.Opens) [Smooth X.π] [IsReduced S] :
    Smooth (opens X U).sub.π :=
  have : IsReduced X.X := Smooth.isReduced X.π
  (opens X U).imm.over ▸ inferInstanceAs (Smooth ((opens X U).imm.hom ≫ X.π))

/-- Comparison with ordinary open subscheme. -/
def opensIso (U : X.X.Opens) [IsReduced X.X] :
    X.openSub U ≅ (opens X U).sub :=
  have : IsReduced (X.openSub U).X := inferInstanceAs (IsReduced U.toScheme)
  (opens X U).identify (X.openImm U) U.range_ι

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma opensIso_imm (U : X.X.Opens) [IsReduced X.X] :
    (opensIso U).hom ≫ (opens X U).imm = X.openImm U := by simp [opensIso]

lemma opensIso_incl {U V : X.X.Opens} [IsReduced X.X] (h : U ≤ V) :
    (opensIso U).hom ≫ incl (show opens X U ≤ opens X V from h) =
      X.openIncl h ≫ (opensIso V).hom := by
  rw [← cancel_mono (opens X V).imm]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma opensIso_map [IsReduced X.X] [IsReduced Y.X] (f : X ⟶ Y)
    (U : X.X.Opens) (V : Y.X.Opens) (h : U ≤ f.hom ⁻¹ᵁ V) :
    (opensIso U).hom ≫ f.restrictLocus (opens X U) (opens Y V) h =
      f.openSub U V h ≫ (opensIso V).hom := by
  rw [← cancel_mono (opens Y V).imm]
  simp

end opens

instance isClosed_imm (Z : Closeds X.X) : IsClosedImmersion (closed X Z).imm.hom :=
  IsClosedImmersion.of_isPreimmersion _ (by rw [range_imm]; exact Z.isClosed)

end Locus

/-! ## Horizontal slices -/

def boxSlice (X : SFT S) (y : base S ⟶ Y) : X ⟶ X.prod Y :=
  pair (𝟙 X) (X.toBase ≫ y)

section
variable (X) (y : base S ⟶ Y)

@[reassoc (attr := simp)]
lemma boxSlice_fst : boxSlice X y ≫ fst _ _ = 𝟙 X := pair_fst ..

@[reassoc (attr := simp)]
lemma boxSlice_snd : boxSlice X y ≫ snd _ _ = X.toBase ≫ y := pair_snd ..

lemma boxSlice_natural (f : X ⟶ W) (g : Y ⟶ Z) :
    boxSlice X y ≫ prodMap f g = f ≫ boxSlice W (y ≫ g) := by
  apply prod_ext
  · simp
  · simp; rw [← Category.assoc f, hom_base (f ≫ _)]

lemma prodMap_slice :
    prodMap (𝟙 X) y = fst _ _ ≫ boxSlice X y := by
  apply prod_ext
  · simp
  · rw [prodMap_snd, Category.assoc, boxSlice_snd, ← Category.assoc]
    congr 1
    exact Subsingleton.elim ..

instance : IsClosedImmersion (boxSlice X y).hom :=
  isClosedImmersion_pair_left (𝟙 X) _

lemma range_boxSlice :
    Set.range (boxSlice X y).hom = (snd X Y).hom ⁻¹' Set.range y.hom := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← comp_hom, boxSlice_snd,
      comp_hom, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  · have : (snd X Y).hom ⁻¹' Set.range y.hom = Set.range (prodMap (𝟙 X) y).hom := by
      rw [range_prodMap]
      simp
    rw [this, prodMap_slice, comp_hom]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩

lemma boxSlice_fst_apply (x : X.X) : (fst _ _).hom ((boxSlice X y).hom x) = x := by
  rw [← Scheme.Hom.comp_apply, ← comp_hom, boxSlice_fst]
  rfl

lemma boxSlice_apply_fst (x : (X.prod Y).X) (h : (snd _ _).hom x ∈ Set.range y.hom) :
    (boxSlice X y).hom ((fst _ _).hom x) = x := by
  have hx : x ∈ Set.range (boxSlice X y).hom := (range_boxSlice X y).symm.subset h
  obtain ⟨x, rfl⟩ := hx
  rw [boxSlice_fst_apply]

end

lemma isClosedImmersion_point (y : base S ⟶ Y) : IsClosedImmersion y.hom :=
  isClosedImmersion_of_comp _ Y.toBase (by
    rw [Subsingleton.elim (y ≫ _) (𝟙 _)]
    infer_instance)

/-- Range of a section. -/
def pointClosed (y : base S ⟶ Y) : Closeds Y.X :=
  have := isClosedImmersion_point y
  ⟨_, y.hom.isClosedEmbedding.isClosed_range⟩

@[simp] lemma coe_pointClosed (y : base S ⟶ Y) :
    (pointClosed y : Set Y.X) = Set.range y.hom := rfl

/-- Closed slice. -/
def sliceClosed (X : SFT S) (y : base S ⟶ Y) : Closeds (X.prod Y).X :=
  (pointClosed y).preimage (snd X Y).hom.continuous

@[simp] lemma coe_sliceClosed (X : SFT S) (y : base S ⟶ Y) :
    (sliceClosed X y : Set (X.prod Y).X) = Set.range (boxSlice X y).hom :=
  (range_boxSlice X y).symm

lemma sliceClosed_eq (X : SFT S) (y : base S ⟶ Y) :
    sliceClosed X y = (pointClosed y).preimage (snd X Y).hom.continuous := rfl

namespace Locus

variable (y : base S ⟶ Y)

@[simp] lemma pull_sliceClosed :
    (closed _ (sliceClosed X y)).pull (boxSlice X y) = ⊤ := by
  apply SetLike.coe_injective
  simp

@[simp] lemma pull_prism (A : X.Locus) :
    (A.pull (fst X Y)).pull (boxSlice X y) = A := by
  rw [← pull_comp, boxSlice_fst, pull_id]

lemma prism_slice (A : (X.prod Y).Locus) :
    (A.pull (boxSlice X y)).pull (fst X Y) ⊓ closed _ (sliceClosed X y) =
      A ⊓ closed _ (sliceClosed X y) := by
  ext x
  simp only [mem_inf, mem_pull]
  refine and_congr_left fun hx => ?_
  rw [boxSlice_apply_fst _ _ _ hx]

end Locus

namespace Hom
variable [IsLocallyNoetherian S] (f : X ⟶ Y)
  {A B : Y.Locus} (h : A ≤ B)

lemma restrictLocus_incl_range :
    (f.restrictLocus (B.pull f) B le_rfl).hom ⁻¹' Set.range (Locus.incl h).hom =
      Set.range (Locus.incl (Locus.pull_mono f h)).hom := by
  rw [Locus.range_incl, Locus.range_incl, Locus.coe_pull]
  ext x
  simp only [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← comp_hom, restrictLocus_imm]

lemma isPullback_restrictLocus (U : Y.X.Opens) (e : A = B ⊓ Locus.opens Y U) :
    IsPullback (f.restrictLocus (A.pull f) A le_rfl).hom
      (Locus.incl (Locus.pull_mono f h)).hom (Locus.incl h).hom
      (f.restrictLocus (B.pull f) B le_rfl).hom := by
  have := Locus.isOpen_incl U e h
  have := Locus.isOpen_incl (f.hom ⁻¹ᵁ U)
    (by rw [e, Locus.pull_inf, Locus.pull_opens]) (Locus.pull_mono f h)
  apply IsOpenImmersion.isPullback
  · rw [← comp_hom, ← comp_hom, restrictLocus_incl_comm]
  · exact SetLike.coe_injective (f.restrictLocus_incl_range h)

end Hom

end SFT
end AlgebraicGeometry
