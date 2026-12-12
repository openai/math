module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
public import OAI.NumberTheory.Transcendence.Geo.Spectral.Tower
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Points and topology of approximation towers

A good tower is a limit of spectral spaces, hence we can test patch
emptiness on the limit. As an application we show that a jointly
surjective family of fp morphisms spreads to a jointly surjective
family at a finite stage.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Filter AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower
open Spectral

universe u

variable {I : Type u} [Preorder I] [OrderTop I] (X : Tower I)


private lemma exists_residue {A B : Scheme.{u}} (f : A ⟶ B) (x : A) (y : B)
    (h : f x = y) :
    ∃ a : B.residueField y ⟶ A.residueField x,
      Spec.map a ≫ B.fromSpecResidueField y = A.fromSpecResidueField x ≫ f := by
  subst y
  exact ⟨_, f.SpecMap_residueFieldMap_fromSpecResidueField x⟩

/-- Compatible points of stages lift to the apex. -/
lemma Limiting.points [Stages I] {X : Tower I} (hX : X.Limiting)
    (x : ∀ i : Stage I, X.obj i)
    (hx : ∀ ⦃i j : Stage I⦄ (h : i.val ≤ j.val), X.map h (x j) = x i) :
    ∃ y : X.obj ⊤, ∀ i, X.map le_top y = x i := by
  choose a ha using fun i j h => exists_residue _ _ _ (@hx i j h)
  let b (i : Stage I) := (X.obj i).fromSpecResidueField (x i)
  let F : Stage I ⥤ CommRingCat.{u} := {
    obj i := (X.obj i).residueField (x i)
    map f := a _ _ (leOfHom f)
    map_id i := Spec.map_injective (by rw [← cancel_mono (b i), ha]; simp [b])
    map_comp {i j k} f g := Spec.map_injective (by
      rw [← cancel_mono (b i), ha, Spec.map_comp, Category.assoc, ha,
        ← Category.assoc, ha, Category.assoc, X.map_comp]) }
  have (i : Stage I) : Nontrivial (F.obj i) := inferInstanceAs (Nontrivial ((X.obj i).residueField (x i)))

  have : Nontrivial (colimit F : CommRingCat) :=
    CommRingCat.FilteredColimits.nontrivial (colimit.isColimit F)
  let z : Spec (colimit F) := Classical.ofNonempty
  obtain ⟨f, hf⟩ := hX.exists_lift (fun i => Spec.map (colimit.ι F i) ≫ b i)
    (by
      intro i j h
      rw [← colimit.w F (homOfLE (show i ≤ j from h)), Spec.map_comp,
        Category.assoc, Category.assoc]
      exact congrArg _ (ha i j h).symm)
  refine ⟨f z, fun i => ?_⟩
  rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply (x i) _

abbrev topTower : TopTower (Stage I) where
  obj i := X.obj i
  tip := X.obj ⊤
  step h := ⟨X.map h, (X.map h).continuous⟩
  proj _ := ⟨X.map le_top, (X.map le_top).continuous⟩
  step_refl _ := by ext; simp
  step_trans _ _ := by ext; simp [← Scheme.Hom.comp_apply]
  step_proj _ := by ext; simp [← Scheme.Hom.comp_apply]

variable [Stages I] [X.Good]

lemma spectralLimit : X.topTower.IsSpectralLimit where
  obj i := show SpectralSpace (X.obj i) from .mk
  tip := show SpectralSpace (X.obj ⊤) from .mk
  step h := (X.map h).isSpectralMap
  proj _ := (X.map le_top).isSpectralMap
  points := X.limiting.points
  detect {x y} h := by
    have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
    have B := isBasis_preimage_isAffineOpen X.diagram X.cone X.isLimit
    refine (specializes_iff_subbasis B.eq_generateFrom).mpr ?_
    rintro _ ⟨_, ⟨i, V, -, rfl⟩, rfl⟩
    exact specializes_iff_forall_open.mp (h i.unop) _ V.isOpen

/-- A local-to-global principle for obtaining eventual results on all points.

`P` is a condition on points, open in patch topology and stable under
passage to a later stage. Suppose that for each limit point the condition
holds at its projection at *some* stage. Then it holds globally at all
sufficiently large stages. -/
lemma eventually_forall (P : ∀ i, X.obj i → Prop)
    (hopen : ∀ i, IsPatchClosed {x | ¬P i x})
    (hmono : ∀ ⦃i j⦄ (h : i ≤ j) x, P i (X.map h x) → P j x)
    (h : ∀ y : X.obj ⊤, ∃ i ≠ ⊤, P i (X.map le_top y)) :
    ∀ᶠ i in stages I, ∀ x, P i x := by
  let a := Classical.ofNonempty (α := Stage I)
  obtain ⟨j, -, hj⟩ := X.spectralLimit.detect_empty
    (fun i (_ : a ≤ i) => {x | ¬P i x}) (fun i _ => hopen i)
    (fun _ _ _ e x hx => mt (hmono e x) hx) (by
      intro y hy
      obtain ⟨i, hi, hiy⟩ := h y
      obtain ⟨j, ej, e⟩ := exists_ge_ge a ⟨i,hi⟩
      exact hy j ej (hmono e _ (by
        change P i (X.map e (X.map le_top y))
        rwa [← Scheme.Hom.comp_apply, map_comp]))) le_rfl
  refine (eventually_ge_stages j.property).mono fun i e x => hmono e x ?_
  exact not_not.mp (Set.eq_empty_iff_forall_notMem.mp hj _)

lemma eventually_forall_open (P : ∀ i, X.obj i → Prop)
    (hopen : ∀ i, IsOpen {x | P i x})
    (hmono : ∀ ⦃i j⦄ (h : i ≤ j) x, P i (X.map h x) → P j x)
    (h : ∀ y : X.obj ⊤, ∃ i ≠ ⊤, P i (X.map le_top y)) :
    ∀ᶠ i in stages I, ∀ x, P i x :=
  X.eventually_forall P (fun i => isPatchClosed_of_isClosed (hopen i).isClosed_compl) hmono h

open Topology

lemma patchClosed {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {s : Set A} (hs : IsConstructible s) : IsPatchClosed s := by
  suffices IsPatchClosed s ∧ IsPatchClosed sᶜ from this.1
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact _ ho hr =>
    exact ⟨isPatchClosed_of_isOpen ho hr.isCompact,
      @IsOpen.isClosed_compl A (constructibleTopology A) _
        (hr.isCompact.isOpen_constructibleTopology_of_isOpen ho)⟩
  | union _ _ _ _ ih jh =>
    rw [Set.compl_union]
    exact ⟨ih.1.union jh.1, ih.2.inter jh.2⟩
  | compl _ _ ih =>
    rw [compl_compl]
    exact ih.symm

lemma eventually_preimage_empty {i : I} (hi : i ≠ ⊤) {s : Set (X.obj i)}
    (hs : IsPatchClosed s) (h : X.map (le_top : i ≤ ⊤) ⁻¹' s = ∅) :
    ∀ᶠ j in stages I, ∀ e : i ≤ j, X.map e ⁻¹' s = ∅ := by
  obtain ⟨j,e,hj⟩ := X.spectralLimit.detect_patch_empty (i := ⟨i,hi⟩) hs h
  change X.map e ⁻¹' s = ∅ at hj
  refine (eventually_ge_stages j.2).mono fun k g _ => ?_
  rw [← X.map_comp e g, Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, hj]
  rfl

lemma eventually_forall_cart (P : ∀ i, X.obj i → Prop)
    (hopen : ∀ i, IsPatchClosed {x | ¬P i x})
    (hcart : ∀ ⦃i j⦄ (h : i ≤ j) x, P i (X.map h x) ↔ P j x)
    (h : ∀ y, P ⊤ y) : ∀ᶠ i in stages I, ∀ x, P i x := by
  obtain ⟨i, hi⟩ := exists_stage I
  exact X.eventually_forall P hopen (fun _ _ e x => (hcart e x).mp)
    (fun y => ⟨i,hi,(hcart _ _).mpr (h y)⟩)

variable {X}

lemma eventually_jointly_surjective_of_pullback {α : Sort*}
    {Y : α → I → Scheme.{u}} (f : ∀ a i, Y a i ⟶ X.obj i)
    (hcart : ∀ a ⦃i j⦄ (e : i ≤ j), ∃ u, IsPullback u (f a j) (f a i) (X.map e))
    (hlfp : ∀ a i, LocallyOfFinitePresentation (f a i))
    (hqc : ∀ a i, QuasiCompact (f a i))
    (hc : ∀ x, ∃ a, x ∈ Set.range (f a ⊤)) :
    ∀ᶠ i in stages I, ∀ x, ∃ a, x ∈ Set.range (f a i) := by
  refine X.eventually_forall_cart _ ?_ ?_ hc
  · intro i
    have e : {x | ¬ ∃ a, x ∈ Set.range (f a i)} = ⋂ a, (Set.range (f a i))ᶜ := by ext; simp
    rw [e]
    refine isPatchClosed_iInter fun a => patchClosed ?_
    rw [isConstructible_compl, ← Set.image_univ]
    exact (f a i).isConstructible_image .univ
  · intro i j h x
    refine exists_congr fun a => ?_
    obtain ⟨u, hu⟩ := hcart a h
    have e := Scheme.image_preimage_eq_of_isPullback hu Set.univ
    simp only [Set.preimage_univ, Set.image_univ] at e
    rw [e]; rfl

lemma eventually_jointly_surjective {α : Sort*}
    {Y : α → Tower I} [∀ a, (Y a).Good] (f : ∀ a i, (Y a).obj i ⟶ X.obj i)
    (hcart : ∀ a, (Y a).Cartesian X (f a))
    (hlfp : ∀ a i, LocallyOfFinitePresentation (f a i))
    (hc : ∀ x, ∃ a, x ∈ Set.range (f a ⊤)) :
    ∀ᶠ i in stages I, ∀ x, ∃ a, x ∈ Set.range (f a i) :=
  eventually_jointly_surjective_of_pullback f (fun a _ _ e => ⟨_, hcart a e⟩) hlfp
    (fun _ _ => inferInstance) hc

instance spreads_surjective : Spreads @Surjective where
  eventually := by
    intro _ _ _ _ Y X _ _ f hf hl h
    exact
      (eventually_jointly_surjective (Y := fun _ : Unit => Y)
        (fun _ => f) (fun _ => hf) (fun _ => hl)
        (fun x => ⟨(), (f ⊤).surjective x⟩)).mono fun _ h' =>
          ⟨fun x => (h' x).choose_spec⟩

/-! ## Opens -/

variable (X)

lemma eventually_isAffine (h : IsAffine (X.obj ⊤)) :
    ∀ᶠ i in stages I, IsAffine (X.obj i) := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,hi⟩ := Scheme.exists_isAffine_of_isLimit X.diagram X.cone X.isLimit
  change IsAffine (X.obj i.unop) at hi
  exact (eventually_ge_stages i.unop.property).mono fun _ e => isAffine_of_isAffineHom (X.map e)

lemma descends_affineOpen (U : (X.obj ⊤).Opens) (h : IsAffineOpen U) :
    ∀ᶠ i in stages I, ∃ V : (X.obj i).Opens, IsAffineOpen V ∧ X.map le_top ⁻¹ᵁ V = U := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,V,hV,e⟩ := exists_isAffineOpen_preimage_eq X.diagram X.cone X.isLimit U h
  exact (eventually_ge_stages i.unop.property).mono fun _ g =>
    ⟨_, hV.preimage (X.map g), by rw [← Scheme.Hom.comp_preimage, map_comp]; exact e⟩

lemma descends_open (U : (X.obj ⊤).Opens) (h : IsCompact (U : Set (X.obj ⊤))) :
    ∀ᶠ i in stages I, ∃ V : (X.obj i).Opens, IsCompact (V : Set (X.obj i)) ∧
      X.map le_top ⁻¹ᵁ V = U := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,V,hV,e⟩ := exists_preimage_eq X.diagram X.cone X.isLimit U h
  exact (eventually_ge_stages i.unop.property).mono fun _ g =>
    ⟨X.map g ⁻¹ᵁ V, QuasiCompact.isCompact_preimage (f := X.map g) _ V.isOpen hV,
      by rw [← Scheme.Hom.comp_preimage, map_comp]; exact e⟩

lemma eventually_preimage_subset {i : I} (hi : i ≠ ⊤) {s t : Set (X.obj i)}
    (hs : IsPatchClosed s) (ht : IsPatchClosed tᶜ)
    (h : X.map (le_top : i ≤ ⊤) ⁻¹' s ⊆ X.map le_top ⁻¹' t) :
    ∀ᶠ j in stages I, ∀ e : i ≤ j, X.map e ⁻¹' s ⊆ X.map e ⁻¹' t :=
  (X.eventually_preimage_empty hi (hs.inter ht) (Set.sdiff_eq_empty.mpr h)).mono
    fun _ g e => Set.sdiff_eq_empty.mp (g e)

lemma eventually_preimage_le {i : I} (hi : i ≠ ⊤) {U V : (X.obj i).Opens}
    (hU : IsCompact (U : Set (X.obj i)))
    (h : X.map (le_top : i ≤ ⊤) ⁻¹ᵁ U ≤ X.map le_top ⁻¹ᵁ V) :
    ∀ᶠ j in stages I, ∀ e : i ≤ j, X.map e ⁻¹ᵁ U ≤ X.map e ⁻¹ᵁ V :=
  X.eventually_preimage_subset hi (isPatchClosed_of_isOpen U.isOpen hU)
    (isPatchClosed_of_isClosed V.isOpen.isClosed_compl) h

lemma eventually_preimage_eq {i : I} (hi : i ≠ ⊤) {U V : (X.obj i).Opens}
    (hU : IsCompact (U : Set (X.obj i))) (hV : IsCompact (V : Set (X.obj i)))
    (h : X.map (le_top : i ≤ ⊤) ⁻¹ᵁ U = X.map le_top ⁻¹ᵁ V) :
    ∀ᶠ j in stages I, ∀ e : i ≤ j, X.map e ⁻¹ᵁ U = X.map e ⁻¹ᵁ V := by
  filter_upwards [X.eventually_preimage_le hi hU h.le, X.eventually_preimage_le hi hV h.ge]
  exact fun _ e e' g => le_antisymm (e g) (e' g)

end OAI.NumberTheory.Transcendence.Spread.Tower
