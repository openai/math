module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Spectral
public import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Extension.Presentation.Core

/-! # Models and local criteria for spreading

Ad hoc definition `DescendsWith P f`: an fp model exists over a finite
stage, satisfying some property `P`. Comparison with a given descent;
if `P` stable under base-change, it suffices to produce *some* such model.

Applications: open immersions spread; affine morphisms spread;
local criteria for spreading; smooth, étale and closed immersion
properties spread by exhibiting *absolute* fp models on affines
(using Mathlib's results on Noetherian descent of smooth algebras).
-/

@[expose] public section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower

universe u
variable {I : Type u} [Preorder I] [OrderTop I] {X S : Tower I}
  {P Q : MorphismProperty Scheme.{u}} {A : Scheme.{u}} {f : A ⟶ S.obj ⊤}

/-- A finite-presentation model with property `P` exists (at all
sufficiently late stages). -/
def DescendsWith (S : Tower I) (P : MorphismProperty Scheme.{u}) (f : A ⟶ S.obj ⊤) : Prop :=
  ∀ᶠ i in stages I, ∃ (B : Scheme.{u}) (g : B ⟶ S.obj i) (a : A ⟶ B),
    IsFP g ∧ IsPullback a f g (S.map le_top) ∧ P g

lemma DescendsWith.weaken (h : S.DescendsWith P f)
    (hle : ∀ {i} {B} (g : B ⟶ S.obj i), IsFP g → P g → Q g) :
    S.DescendsWith Q f :=
  h.mono fun _ ⟨_, _, _, hfp, sq, hp⟩ => ⟨_, _, _, hfp, sq, hle _ hfp hp⟩

/-- Extend a cartesian square along a factorization. -/
lemma pullback_step {B C D E : Scheme.{u}} {g : B ⟶ E} {c : C ⟶ D} {d : D ⟶ E}
    {f : A ⟶ C} {a : A ⟶ B} (sq : IsPullback a f g (c ≫ d)) :
    ∃ b, IsPullback b f (pullback.snd g d) c := by
  obtain ⟨b, e, e'⟩ := (IsPullback.of_hasPullback g d).exists_lift a (f ≫ c)
    (by rw [sq.w, Category.assoc])
  exact ⟨b, IsPullback.of_right (by rw [e]; exact sq) e' (IsPullback.of_hasPullback g d)⟩

lemma DescendsWith.iff_after [Stages I] {i : I} (hi : i ≠ ⊤) :
    S.DescendsWith P f ↔ (S.after hi).DescendsWith P f := eventually_after hi

section
variable [P.IsStableUnderBaseChange]

lemma DescendsWith.of_stage [Stages I] {i : I} (hi : i ≠ ⊤) {B : Scheme.{u}}
    {g : B ⟶ S.obj i} [IsFP g] {a : A ⟶ B} (sq : IsPullback a f g (S.map le_top))
    (hp : P g) : S.DescendsWith P f := by
  refine (eventually_ge_stages hi).mono fun j e => ?_
  rw [← S.map_comp e le_top] at sq
  obtain ⟨b, hb⟩ := pullback_step sq
  exact ⟨_, _, _, inferInstance, hb, P.pullback_snd _ _ hp⟩

private lemma familyOfSquare [OrderBot I]
    {B : Scheme.{u}} {g : B ⟶ S.obj ⊥} [IsFP g] {a : A ⟶ B}
    (sq : IsPullback a f g (S.map le_top)) (hp : P g) :
    ∃ (X : Tower I) (u : ∀ i, X.obj i ⟶ S.obj i),
      X.Cartesian S u ∧ (∀ i, IsFP (u i)) ∧ (∀ i, P (u i)) ∧ X.obj ⊤ = A ∧ u ⊤ ≍ f := by
  classical
  let Data (i : I) := {p : Σ W : Scheme.{u}, W ⟶ S.obj i //
    ∃ v : p.1 ⟶ B, IsPullback v p.2 g (S.map bot_le)}
  let defaultData (i) : Data i := ⟨⟨_, _⟩, _, IsPullback.of_hasPullback _ _⟩
  let apexData : Data ⊤ := ⟨⟨A, f⟩, a, sq⟩
  let d := Function.update defaultData ⊤ apexData
  choose v hv using fun i => (d i).property
  refine ⟨_, _, (cartesian_const g).ofPullback S.natural_bot hv, ?_, ?_, ?_⟩
  · exact fun i => MorphismProperty.of_isPullback (P := @IsFP) (hv i) inferInstance
  · exact fun i => P.of_isPullback (hv i) hp
  · exact Sigma.mk.inj (congrArg Subtype.val (show d ⊤ = apexData from Function.update_self ..))

/-- Obtain a cartesian family with prescribed generic fiber. -/
lemma DescendsWith.family (h : S.DescendsWith P f) :
    ∀ᶠ i in stages I, ∀ hi : i ≠ ⊤,
      ∃ (X : Tower (After hi)) (u : ∀ j, X.obj j ⟶ (S.after hi).obj j),
      X.Cartesian (S.after hi) u ∧ (∀ j, IsFP (u j)) ∧ (∀ j, P (u j)) ∧
        X.obj ⊤ = A ∧ u ⊤ ≍ f :=
  h.mono fun _ ⟨_, _, _, _, sq, hp⟩ hi => familyOfSquare (S := S.after hi) sq hp

private lemma iso_of_heq {B C : Scheme.{u}} {u : A ⟶ C} {v : B ⟶ C}
    (h : B = A) (e : v ≍ u) : ∃ i : A ⟶ B, IsIso i ∧ i ≫ v = u := by
  cases h
  cases e
  exact ⟨𝟙 _, inferInstance, Category.id_comp _⟩

lemma Cartesian.spread_of_model [Stages I] [X.Good] [S.Good]
    {g : ∀ i, X.obj i ⟶ S.obj i} (hg : X.Cartesian S g)
    (hl : ∀ i, LocallyOfFinitePresentation (g i)) (h : S.DescendsWith P (g ⊤)) :
    ∀ᶠ i in stages I, P (g i) := by
  obtain ⟨i, hi, hi'⟩ := h.family.exists_stage
  obtain ⟨Y, u, hu, hfp, hp, e, e'⟩ := hi' hi
  obtain ⟨b, hb, hb'⟩ := iso_of_heq e e'
  have := hu.good hfp
  rw [eventually_after hi]
  filter_upwards [hu.descends_with (fun _ => inferInstance) (hg.after hi) (fun _ => hl _)
    b hb' (@IsIso Scheme _) hb]
  rintro j ⟨a, eq, -, ha⟩
  have sq : IsPullback a (g j.val) (u j) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [eq, Category.comp_id]⟩
  exact P.of_isPullback sq (hp j)

lemma Cartesian.spread_factorization [Stages I] [X.Good] [S.Good] [Spreads Q]
    {g : ∀ i, X.obj i ⟶ S.obj i} (hg : X.Cartesian S g)
    (hl : ∀ i, LocallyOfFinitePresentation (g i))
    (hf : S.DescendsWith P f) {a : X.obj ⊤ ⟶ A} (ha : Q a) (he : a ≫ f = g ⊤) :
    ∀ᶠ i in stages I, ∃ (B : Scheme.{u}) (u : B ⟶ S.obj i) (b : X.obj i ⟶ B)
      (c : A ⟶ B), b ≫ u = g i ∧ IsFP u ∧ P u ∧ Q b ∧
      IsPullback c f u (S.map le_top) ∧ IsPullback (X.map le_top) a b c := by
  obtain ⟨i, hi, hi'⟩ := hf.family.exists_stage
  obtain ⟨Y, u, hu, hfp, hp, rfl, e⟩ := hi' hi
  cases e
  have := hu.good hfp
  exact (eventually_after hi).mpr ((hu.descends_with (fun _ => inferInstance) (hg.after hi)
    (fun _ => hl _) a he Q ha).mono fun j ⟨b, eq, sq, hb⟩ =>
      ⟨_, _, _, _, eq, hfp _, hp _, hb, hu le_top, sq⟩)

end

/-! ## Open immersions -/

variable [Stages I] [S.Good]

lemma descendsWith_open [CompactSpace A] (f : A ⟶ S.obj ⊤) [IsOpenImmersion f] :
    S.DescendsWith @IsOpenImmersion f := by
  refine (S.descends_open f.opensRange (isCompact_range f.continuous)).mono ?_
  rintro i ⟨U, hU, he⟩
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have hs : Set.range (f ≫ S.map le_top) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change f x ∈ S.map le_top ⁻¹ᵁ U
    rw [he]
    exact ⟨x, rfl⟩
  refine ⟨_, U.ι, IsOpenImmersion.lift _ _ hs, .mk, ?_, inferInstance⟩
  exact IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac ..).symm
    ((congrArg _ U.opensRange_ι).trans he)

instance : Spreads @IsOpenImmersion where
  eventually hf hl _ := hf.spread_of_model hl (descendsWith_open _)

lemma immersion_fp_factorization [CompactSpace A]
    {B : Scheme.{u}} [QuasiSeparatedSpace B] (a : A ⟶ B) [IsImmersion a] :
    ∃ (C : Scheme.{u}) (b : A ⟶ C) (c : C ⟶ B), CompactSpace C ∧
      IsClosedImmersion b ∧ IsOpenImmersion c ∧ b ≫ c = a := by
  obtain ⟨D, d, e, hd, he, rfl⟩ := IsImmersion.isImmersion_iff_exists.mp (inferInstance : IsImmersion a)
  have := quasiSeparatedSpace_of_quasiSeparated e
  obtain ⟨s, hs, ho, h, -⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (isCompact_range d.continuous) isOpen_univ (Set.subset_univ _)
  let U : D.Opens := ⟨s, ho⟩
  have h' : Set.range d ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact h
  let b := IsOpenImmersion.lift _ _ h'
  have eq : b ≫ U.ι = d := IsOpenImmersion.lift_fac ..
  have : IsClosedImmersion (b ≫ U.ι) := eq.symm ▸ hd
  exact ⟨_, b, U.ι ≫ e, isCompact_iff_compactSpace.mp hs, IsClosedImmersion.of_comp _ U.ι,
    inferInstance, by rw [← Category.assoc, eq]⟩

instance [Spreads @IsClosedImmersion.{u}] : Spreads @IsImmersion.{u} where
  eventually := by
    intro _ _ _ _ _ _ _ _ f hf hl _
    obtain ⟨C, b, c, _, hb, hc, eq⟩ := immersion_fp_factorization (f ⊤)
    filter_upwards [hf.spread_factorization hl (descendsWith_open c) (Q := @IsClosedImmersion) hb eq]
    rintro i ⟨_, _, _, _, e, _, _, _, _⟩
    rw [← e]
    infer_instance

/-! ## Restriction to opens -/

section
omit [OrderTop I] [Stages I] [S.Good]

/-- Compatible family of opens of a tower. -/
def OpenFamily (S : Tower I) (U : ∀ i, (S.obj i).Opens) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), S.map h ⁻¹ᵁ U i = U j

lemma openFamily_bot [OrderBot I] (S : Tower I) (U : (S.obj ⊥).Opens) :
    S.OpenFamily (fun _ => S.map bot_le ⁻¹ᵁ U) :=
  fun _ _ _ => by rw [← Scheme.Hom.comp_preimage, map_comp]

variable {U : ∀ i, (S.obj i).Opens} {V : ∀ i, (X.obj i).Opens}
  {g : ∀ i, X.obj i ⟶ S.obj i}

namespace OpenFamily
variable (hU : S.OpenFamily U)
include hU

lemma preimage (hg : X.Natural S g) : X.OpenFamily (fun i => g i ⁻¹ᵁ U i) :=
  fun _ _ e => by rw [← Scheme.Hom.comp_preimage, hg e, Scheme.Hom.comp_preimage, hU e]

/-- Restrict tower to open family. -/
@[implicit_reducible] def tower : Tower I where
  obj i := U i
  map h := (S.map h).resLE _ _ (hU h).ge
  map_refl i := by
    rw [← cancel_mono (U i).ι, Scheme.Hom.resLE_comp_ι, map_refl]
    simp
  map_comp {i _ _} _ _ := by
    rw [← cancel_mono (U i).ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
      Category.assoc, map_comp]

lemma cartesian : hU.tower.Cartesian S (fun i => (U i).ι) :=
  fun _ _ h => IsOpenImmersion.isPullback _ _ _ _ (Scheme.Hom.resLE_comp_ι ..).symm
    (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, hU h])

end OpenFamily

lemma Cartesian.of_openFamily (hg : X.Cartesian S g)
    (hU : S.OpenFamily U) (hV : X.OpenFamily V) {a : ∀ i, (V i : Scheme) ⟶ (U i : Scheme)}
    (ha : ∀ i, a i ≫ (U i).ι = (V i).ι ≫ g i) :
    hV.tower.Cartesian hU.tower a := by
  refine Natural.cartesian_of_comp_eq ?_ hU.cartesian (hV.cartesian.comp hg) ha
  intro i j h
  rw [← cancel_mono (U i).ι, Category.assoc, ha, hV.cartesian.w_assoc, hg.w,
    Category.assoc, hU.cartesian.w, ← Category.assoc (a j), ha, Category.assoc]

lemma Cartesian.restrict (hg : X.Cartesian S g) (hU : S.OpenFamily U) :
    (hU.preimage hg.natural).tower.Cartesian hU.tower (fun i => g i ∣_ U i) :=
  hg.of_openFamily _ _ fun _ => (isPullback_morphismRestrict ..).w

lemma Cartesian.resLE (hg : X.Cartesian S g) (hU : S.OpenFamily U) (hV : X.OpenFamily V)
    (h : ∀ i, V i ≤ g i ⁻¹ᵁ U i) :
    hV.tower.Cartesian hU.tower (fun i => (g i).resLE _ _ (h i)) :=
  hg.of_openFamily _ _ fun _ => Scheme.Hom.resLE_comp_ι ..

end

omit [Stages I] in
lemma exists_affine_cover [OrderBot I] :
    ∃ (J : Type u) (_ : Finite J) (U : J → ∀ i, (S.obj i).Opens),
      (∀ j, S.OpenFamily (U j)) ∧ (∀ j i, IsAffineOpen (U j i)) ∧
      (∀ i, ⨆ j, U j i = (⊤ : (S.obj i).Opens)) := by
  let 𝒰 := (S.obj ⊥).affineCover.finiteSubcover
  exact ⟨_, inferInstance, _, fun j => S.openFamily_bot (𝒰.f j).opensRange,
    fun j i => (isAffineOpen_opensRange _).preimage _,
    fun i => by rw [← Scheme.Hom.preimage_iSup, 𝒰.iSup_opensRange]; rfl⟩

lemma OpenFamily.good {U : ∀ i, (S.obj i).Opens} (hU : S.OpenFamily U)
    (hc : ∀ i, IsCompact (U i : Set (S.obj i))) : hU.tower.Good := by
  exact hU.cartesian.good fun i => by
    let : CompactSpace (U i).toScheme := isCompact_iff_compactSpace.mp (hc i)
    let : QuasiCompact (U i).ι := quasiCompact_of_compactSpace _
    exact .mk

/-! ## Local criteria -/

set_option backward.isDefEq.respectTransparency.types false in
/-- For properties local on target we may assume all targets affine. -/
lemma spreads_of_target [IsZariskiLocalAtTarget P]
    (h : ∀ {I : Type u} [Preorder I] [OrderTop I] [Stages I] [OrderBot I]
      {X S : Tower I} [X.Good] [S.Good] {g : ∀ i, X.obj i ⟶ S.obj i},
      X.Cartesian S g → (∀ i, IsFP (g i)) → P (g ⊤) → (∀ i, IsAffine (S.obj i)) →
      ∀ᶠ i in stages I, P (g i)) :
    Spreads P where
  eventually := by
    intro J _ _ _ Y T _ _ g hg hl hp
    obtain ⟨j, hj⟩ := exists_stage J
    obtain ⟨K, _, U, hU, ha, hc⟩ := exists_affine_cover (S := T.after hj)
    have (i : J) : IsFP (g i) := .mk
    rw [eventually_after hj]
    let f (i : After hj) : (Y.after hj).obj i ⟶ (T.after hj).obj i := g i.val
    suffices ∀ᶠ i in stages (After hj), ∀ k, P (f i ∣_ U k i) from
      this.mono fun i => IsZariskiLocalAtTarget.of_iSup_eq_top _ (hc i)
    rw [eventually_all]
    intro k
    have hcart := (hg.after hj).restrict (hU k)
    have hfp (i : After hj) : IsFP (f i ∣_ U k i) :=
      IsZariskiLocalAtTarget.restrict (P := @IsFP) inferInstance _
    have := (hU k).good (fun i => (ha k i).isCompact)
    have := hcart.good hfp
    exact h hcart hfp (IsZariskiLocalAtTarget.restrict hp _) (ha k)

/-- For properties local on both source and target we may assume
both source and target affine. -/
lemma spreads_of_source [IsZariskiLocalAtTarget P] [IsZariskiLocalAtSource P]
    (h : ∀ {I : Type u} [Preorder I] [OrderTop I] [Stages I] [OrderBot I]
      {X S : Tower I} [X.Good] [S.Good] {g : ∀ i, X.obj i ⟶ S.obj i},
      X.Cartesian S g → (∀ i, IsFP (g i)) → P (g ⊤) →
      (∀ i, IsAffine (X.obj i)) → (∀ i, IsAffine (S.obj i)) →
      ∀ᶠ i in stages I, P (g i)) :
    Spreads P := by
  apply spreads_of_target
  intro J _ _ _ _ Y T _ _ g hg hl hp ht
  obtain ⟨K, _, U, hU, ha, hc⟩ := exists_affine_cover (S := Y)
  suffices ∀ᶠ i in stages J, ∀ k, P ((U k i).ι ≫ g i) from
    this.mono fun i => IsZariskiLocalAtSource.of_iSup_eq_top _ (hc i)
  rw [eventually_all]
  intro k
  have (i : J) : IsAffine (U k i) := ha k i
  have (i : J) : IsFP (U k i).ι := .mk
  have := (hU k).good (fun i => (ha k i).isCompact)
  exact h ((hU k).cartesian.comp hg) (fun _ => inferInstance)
    (IsZariskiLocalAtSource.comp hp _) (ha k) ht

set_option backward.isDefEq.respectTransparency.types false in
instance : Spreads @IsAffineHom := spreads_of_target (by
  intro _ _ _ _ _ Y T _ _ g _ _ hp ht
  exact (Y.eventually_isAffine (isAffine_of_isAffineHom (g ⊤))).mono fun _ _ =>
    isAffineHom_of_isAffine _)

/-! ## Fixed models -/

lemma descends_abs {B : Scheme.{u}} [LocallyOfFinitePresentation (terminal.from B)]
    (b : S.obj ⊤ ⟶ B) :
    ∀ᶠ i in stages I, ∃ c : S.obj i ⟶ B, S.map le_top ≫ c = b :=
  let ⟨_, hi⟩ := exists_stage I
  (S.descends_map hi (terminal.from B) (terminal.from _) b (terminal.hom_ext ..)).mono
    fun _ ⟨_, _, hc, _⟩ => ⟨_, hc⟩

lemma DescendsWith.of_fixed [P.IsStableUnderBaseChange]
    {B C : Scheme.{u}} [LocallyOfFinitePresentation (terminal.from C)] {g : B ⟶ C}
    [IsFP g] {a : A ⟶ B} {b : S.obj ⊤ ⟶ C} (sq : IsPullback a f g b) (hp : P g) :
    S.DescendsWith P f := by
  refine (descends_abs b).mono ?_
  rintro i ⟨c, rfl⟩
  obtain ⟨_, hs⟩ := pullback_step sq
  exact ⟨_, _, _, inferInstance, hs, P.pullback_snd _ _ hp⟩

lemma isFP_spec_finiteType (R : Type u) [CommRing R] [Algebra ℤ R] [Algebra.FiniteType ℤ R] :
    IsFP (terminal.from (Spec (.of R))) := by
  let g := (algebraMap ℤ R).comp ULift.ringEquiv.{0, u}.toRingHom
  have hg : g.FinitePresentation :=
    (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)).comp
        (.of_bijective ULift.ringEquiv.bijective)
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom g)) :=
    HasRingHomProperty.Spec_iff.mpr hg
  let hiso := specULiftZIsTerminal.{u}.uniqueUpToIso terminalIsTerminal
  rw [terminal.hom_ext (terminal.from _) (Spec.map (CommRingCat.ofHom g) ≫ hiso.hom)]
  exact .mk

/-- Property of admitting a model over an absolute fp base. -/
def fixedModel (P : MorphismProperty Scheme.{u}) : MorphismProperty Scheme.{u} :=
  fun _ _ f => ∃ (B C : Scheme.{u}) (g : B ⟶ C) (a : _ ⟶ B) (b : _ ⟶ C),
    IsPullback a f g b ∧ IsFP g ∧ IsFP (terminal.from C) ∧ P g

lemma fixedModel_descendsWith [P.IsStableUnderBaseChange] (h : fixedModel P f) :
    S.DescendsWith P f := by
  obtain ⟨_, _, _, _, _, sq, _, _, hp⟩ := h
  exact .of_fixed sq hp

instance : (fixedModel P).IsStableUnderBaseChange where
  of_isPullback := by
    rintro _ _ _ _ _ _ _ _ sq ⟨_, _, _, _, _, hs, h⟩
    exact ⟨_, _, _, _, _, sq.paste_horiz hs, h⟩

open scoped TensorProduct
local notation "sp[" R "," B "]" => Spec.map (CommRingCat.ofHom (algebraMap R B))

lemma fixedModel_tensor {R B R₀ B₀ : Type u} [CommRing R] [CommRing B] [CommRing R₀]
    [CommRing B₀] [Algebra R B] [Algebra R₀ B₀] [Algebra R₀ R] [Algebra ℤ R₀] [Algebra.FiniteType ℤ R₀]
    [Algebra.FinitePresentation R₀ B₀] (e : R ⊗[R₀] B₀ ≃ₐ[R] B)
    (hp : P sp[R₀, B₀]) : fixedModel P sp[R, B] := by
  have : LocallyOfFinitePresentation sp[R₀, B₀] :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let g := Spec.map e.toRingEquiv.toCommRingCatIso.hom
  have sq : IsPullback (g ≫ (pullbackSpecIso R₀ R B₀).inv) sp[R, B]
      (pullback.fst _ _) (𝟙 _) := by
    apply IsPullback.of_horiz_isIso
    constructor
    dsimp only [g]
    rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp, Category.comp_id]
    congr 1
    ext r
    exact e.commutes r
  exact ⟨_, _, _, _, _, sq.paste_horiz (.flip (.of_hasPullback _ _)), .mk, isFP_spec_finiteType _, hp⟩

lemma fixedModel_affine [P.IsStableUnderBaseChange]
    (h : ∀ (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
      [Algebra.FinitePresentation R B], P sp[R, B] → fixedModel P sp[R, B])
    {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] (hp : P g) : fixedModel P g := by
  let := g.appTop.hom.toAlgebra
  have : Algebra.FinitePresentation Γ(Y, ⊤) Γ(A, ⊤) :=
    HasRingHomProperty.iff_of_isAffine.mp (inferInstance : LocallyOfFinitePresentation g)
  have sq : IsPullback A.isoSpec.hom g (Spec.map g.appTop) Y.isoSpec.hom :=
    .of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality g⟩
  have sq' : IsPullback A.isoSpec.inv (Spec.map g.appTop) g Y.isoSpec.inv :=
    .of_horiz_isIso ⟨by rw [Iso.inv_comp_eq, ← Category.assoc, sq.w, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩
  exact (fixedModel P).of_isPullback sq
    (h Γ(Y, ⊤) Γ(A, ⊤) (P.of_isPullback sq' hp))

lemma fixedModel_top_affine {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] : fixedModel ⊤ g := by
  refine fixedModel_affine ?_ g trivial
  intro R B _ _ _ _ _
  let p := Algebra.Presentation.ofFinitePresentation R B
  exact fixedModel_tensor (p.tensorModelOfHasCoeffsEquiv p.Core) trivial

lemma fixedModel_smooth_affine {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [Smooth g] : fixedModel @Smooth g := by
  refine fixedModel_affine ?_ g inferInstance
  intro R B _ _ _ _ hp
  have : Algebra.Smooth R B := RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hp)
  obtain ⟨R₀, B₀, _, _, h, _, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ R B
  have : Algebra.FiniteType ℤ R₀ := (R₀.fg_iff_finiteType).mp h
  exact fixedModel_tensor e.symm (HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance))

set_option backward.isDefEq.respectTransparency.types false in
instance : Spreads @Smooth := spreads_of_source (by
  intro _ _ _ _ _ _ _ _ _ _ hg hl hp _ _
  exact hg.spread_of_model (fun _ => inferInstance)
    (fixedModel_descendsWith (fixedModel_smooth_affine _)))

lemma fixedModel_etale_affine {Y : Scheme.{u}} [IsAffine A] [IsAffine Y] (g : A ⟶ Y)
    [Etale g] : fixedModel @Etale g := by
  refine fixedModel_affine ?_ g inferInstance
  intro R B _ _ _ _ hp
  have : Algebra.Etale R B := RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hp)
  obtain ⟨R₀, B₀, _, _, h, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ R B
  have : Algebra.FiniteType ℤ R₀ := (R₀.fg_iff_finiteType).mp h
  exact fixedModel_tensor e.symm (HasRingHomProperty.Spec_iff.mpr
    (RingHom.etale_algebraMap.mpr inferInstance))

set_option backward.isDefEq.respectTransparency.types false in
instance : Spreads @Etale := spreads_of_source (by
  intro _ _ _ _ _ _ _ _ _ _ hg hl hp _ _
  exact hg.spread_of_model (fun _ => inferInstance)
    (fixedModel_descendsWith (fixedModel_etale_affine _)))

lemma fixedModel_spec_closed (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FinitePresentation R B] (h : Function.Surjective (algebraMap R B)) :
    fixedModel @IsClosedImmersion sp[R, B] := by
  -- Choose a finite presentation with no variables, to ensure
  -- surjectivity also on the model.
  let g := Algebra.Generators.ofSurjectiveAlgebraMap.{0} h
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (g.fg_ker_of_finitePresentation R B)
  let p := Algebra.Presentation.mk g s hs
  refine fixedModel_tensor (p.tensorModelOfHasCoeffsEquiv p.Core)
    (IsClosedImmersion.spec_of_surjective _ ?_)
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, rfl⟩ := MvPolynomial.C_surjective _ y
  exact ⟨a, rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma fixedModel_closed_affine {Y : Scheme.{u}} [IsAffine Y] (g : A ⟶ Y)
    [LocallyOfFinitePresentation g] [IsClosedImmersion g] :
    fixedModel @IsClosedImmersion g := by
  obtain ⟨_, h⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine g
  let := g.appTop.hom.toAlgebra
  have : Algebra.FinitePresentation Γ(Y, ⊤) Γ(A, ⊤) :=
    HasRingHomProperty.iff_of_isAffine.mp (inferInstance : LocallyOfFinitePresentation g)
  exact (fixedModel @IsClosedImmersion).of_isPullback
    (.of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality g⟩) (fixedModel_spec_closed _ _ h)

instance : Spreads @IsClosedImmersion := spreads_of_target (by
  intro _ _ _ _ _ _ _ _ _ _ hg hl hp _
  exact hg.spread_of_model (fun _ => inferInstance)
    (fixedModel_descendsWith (fixedModel_closed_affine _)))

lemma basicFacts_of_approximation [Approximation.{u}] : BasicFacts.{u} := by
  constructor <;> infer_instance

end OAI.NumberTheory.Transcendence.Spread.Tower
