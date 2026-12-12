module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsProjective
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactSituations
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Flat.Localization

/-!
# Localization and dévissage for presented modules

Restriction from a quotient ring realizes the subcategory of modules annihilated by an
ideal; filtering by powers will apply dévissage to the subcategory of modules supported
on the corresponding closed subset.

Extension of scalars to a localization of a noetherian ring is a localization in a
strong sense: any localized arrow lifts after shrinking the source by a mono which
becomes invertible, and there are enough objects without torsion.
-/

open CategoryTheory Limits

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Presented

@[expose] public section

variable {R S Q : Type} [CommRing R] [CommRing S] [CommRing Q]
variable {X Y Z : Presented R}

/-! ### Closed immersions -/

def annihilated (I : Ideal R) : ObjectProperty (Presented R) :=
  fun X => I ≤ Module.annihilator R X

theorem scalar_eq_zero {r : R} :
    scalar r X = 0 ↔ r ∈ Module.annihilator R X := by
  rw [Module.mem_annihilator_iff_lsmul_eq_zero]
  exact homEquiv.injective.eq_iff.symm

theorem annihilated_one_iff : annihilated 1 X ↔ IsZero X := by
  rw [annihilated, Ideal.one_eq_top, top_le_iff, Module.annihilator_eq_top_iff, isZero_iff]

theorem annihilated_span_iff {r : R} :
    annihilated (Ideal.span {r}) X ↔ r ∈ Module.annihilator R X :=
  Ideal.span_singleton_le_iff_mem _

theorem annihilated_anti : Antitone (annihilated (R := R)) :=
  fun _ _ h _ hX => h.trans hX

theorem annihilated_closedSQ (I : Ideal R) : ClosedSQ (annihilated I) where
  zero h := annihilated_anti (show I ≤ 1 by simp [Ideal.one_eq_top]) _ (annihilated_one_iff.mpr h)
  sum b hx hy := by
    rw [annihilated, b.linEquiv.annihilator_eq, Module.annihilator_prod]
    exact le_inf hx hy
  sub hf h := LE.le.trans h (LinearMap.annihilator_le_of_injective _ hf.injective)
  quot hf h := LE.le.trans h (LinearMap.annihilator_le_of_surjective _ hf.surjective)

theorem annihilated_map (α : R →+* S) {I : Ideal R} (h : annihilated I X) :
    annihilated (I.map α) (X.map α) := by
  rw [annihilated, Ideal.map_le_iff_le_comap]
  intro r hr
  rw [Ideal.mem_comap, ← scalar_eq_zero, ← mapHom_scalar, scalar_eq_zero.mpr (h hr)]
  exact (baseChange α).map_zero X X

theorem exists_ses_annihilated [IsNoetherianRing R] {I J : Ideal R}
    (h : annihilated (I * J) Y) :
    ∃ (X Z : Presented R) (f : X ⟶ Y) (g : Y ⟶ Z),
      SES f g ∧ annihilated I X ∧ annihilated J Z ∧
      ∀ ⦃W : Presented R⦄ (k : W ⟶ Y), annihilated I W → k ≫ g = 0 := by
  let N := Submodule.torsionBySet R Y I
  have := Module.finitePresentation_of_finite R N
  obtain ⟨X, ⟨e⟩⟩ := exists_equiv N (R := R)
  let f := ofLinear (N.subtype.comp e.toLinearMap)
  obtain ⟨Z, g, s⟩ := (adMono_iff (f := f)).mpr (N.subtype_injective.comp e.injective)
  have hz {y : Y} (hy : ∀ r ∈ I, r • y = 0) : g.lin y = 0 := by
    have : y ∈ N := by
      rw [Submodule.mem_torsionBySet_iff]
      exact fun a => hy _ a.property
    exact (s.shortExact.exact y).mpr
      ⟨e.symm ⟨y, this⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  refine ⟨_, _, f, g, s, ?_, ?_, ?_⟩
  · rw [annihilated, e.annihilator_eq]
    intro r hr
    rw [Module.mem_annihilator]
    rintro ⟨y, hy⟩
    rw [Submodule.mem_torsionBySet_iff] at hy
    exact Subtype.ext (hy ⟨r, hr⟩)
  · intro r hr
    rw [Module.mem_annihilator, s.shortExact.surj.forall]
    intro y
    rw [← map_smul]
    apply hz
    intro a ha
    rw [← mul_smul]
    exact Module.mem_annihilator.mp (h (Ideal.mul_mem_mul ha hr)) _
  · intro W k hk
    ext w
    change g.lin (k.lin w) = 0
    apply hz
    intro r hr
    rw [← map_smul, Module.mem_annihilator.mp (hk hr), map_zero]

/-- A surjective ring hom with given kernel ideal. -/
structure QuotientBy (I : Ideal R) (φ : R →+* S) : Prop where
  surj : Function.Surjective φ
  ker : RingHom.ker φ = I

namespace QuotientBy

theorem standard (I : Ideal R) : QuotientBy I (Ideal.Quotient.mk I) :=
  ⟨Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

variable {I : Ideal R} {φ : R →+* S} (q : QuotientBy I φ)
include q

theorem noetherian [IsNoetherianRing R] : IsNoetherianRing S :=
  isNoetherianRing_of_surjective R S φ q.surj

theorem fp [IsNoetherianRing R] : ModuleFP φ :=
  ModuleFP.of_surjective q.surj

variable [IsNoetherianRing R]

abbrev push : Presented S ⥤ Presented R :=
  restrict φ q.fp

theorem ann_push (M : Presented S) : annihilated I (q.push.obj M) := by
  simpa [annihilated, q.ker] using ann_restrict φ q.fp M

theorem mem_essImage_push {X : Presented R} :
    q.push.essImage X ↔ annihilated I X := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact (annihilated_closedSQ I).toClosedSums.iso e (q.ann_push M)
  · intro h
    have := isIso_restrictUnit φ q.fp q.surj (X := X) (by rw [q.ker]; exact h)
    exact ⟨X.map φ, ⟨(asIso ((restrictUnit φ q.fp).app X)).symm⟩⟩

theorem isIso_whisker_restrictUnit {C : Type*} [Category* C]
    (F : C ⥤ Presented R) (hF : ∀ i, annihilated I (F.obj i)) :
    IsIso (Functor.whiskerLeft F (restrictUnit φ q.fp)) :=
  have : ∀ i, IsIso ((Functor.whiskerLeft F (restrictUnit φ q.fp)).app i) :=
    fun i => isIso_restrictUnit φ q.fp q.surj (by rw [q.ker]; exact hF i)
  NatIso.isIso_of_isIso_app _

theorem counit : Nonempty (q.push ⋙ baseChange φ ≅ 𝟭 _) :=
  have := isIso_restrictCounit φ q.fp q.surj
  ⟨asIso (restrictCounit φ q.fp)⟩

/-- Base change for closed immersions. -/
theorem base_change {D : Type} [CommRing D] [IsNoetherianRing Q]
    (α : R →+* Q) {J : Ideal Q} {ψ : Q →+* D}
    (p : QuotientBy J ψ) (hJ : I.map α = J)
    (β : S →+* D) (h : β.comp φ = ψ.comp α) :
    Nonempty (q.push ⋙ baseChange α ≅ baseChange β ⋙ p.push) := by
  let F := q.push ⋙ baseChange α
  have := p.isIso_whisker_restrictUnit F (by
    intro M
    rw [← hJ]
    exact annihilated_map _ (q.ann_push M))
  refine ⟨(@asIso _ _ _ _ _ this) ≪≫ ?_⟩
  refine Functor.isoWhiskerRight (show F ⋙ baseChange ψ ≅ baseChange β from ?_) p.push
  dsimp [F]
  rw [Functor.assoc, ← baseChange_comp, ← h, baseChange_comp, ← Functor.assoc]
  exact Functor.isoWhiskerRight q.counit.some _

theorem base_change_id [IsNoetherianRing Q]
    (α : R →+* Q) {J : Ideal Q} {ψ : Q →+* S}
    (p : QuotientBy J ψ) (hJ : I.map α = J) (h : φ = ψ.comp α) :
    Nonempty (q.push ⋙ baseChange α ≅ p.push) := by
  simpa [baseChange_id, Functor.id_comp] using q.base_change α p hJ (RingHom.id S) h

end QuotientBy

/-! ### Central localization -/

section Loc

open scoped Scalars

variable (T : Submonoid R) (S) [Algebra R S] [IsLocalization T S]

instance (X : Presented R) : IsLocalizedModule T (X.unitLinear S) :=
  (isLocalizedModule_iff_isBaseChange T S _).mpr (X.isBaseChange_unitLinear S)

include T

local notation "φ" => algebraMap R S

theorem surj_unit_loc (y : X.map φ) :
    ∃ (t : T) (x : X), φ t • y = X.unit φ x := by
  obtain ⟨⟨x, t⟩, h⟩ := IsLocalizedModule.surj T (X.unitLinear S) y
  exact ⟨t, x, h⟩

theorem of_unit_zero_loc {x : X} (h : X.unit φ x = 0) :
    ∃ t : T, (t : R) • x = 0 := by
  obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := T) (f := X.unitLinear S)
    (h.trans (map_zero _).symm)
  rw [smul_zero] at ht
  exact ⟨t, ht⟩

theorem of_unit_zero_loc_finite {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (f : M →ₗ[R] X) (h : ∀ x, X.unit φ (f x) = 0) :
    ∃ t : T, ∀ x, (t : R) • f x = 0 := by
  obtain ⟨t, ht⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule T
    (X.unitLinear S) f 0 (by ext; simp [h])
  rw [smul_zero] at ht
  exact ⟨t, LinearMap.congr_fun ht⟩

theorem isExactFn_loc : IsExactFn (baseChange φ) :=
  have := IsLocalization.flat S T
  isExactFn_baseChange

theorem scalar_map_iso_loc (t : T) :
    IsIso ((baseChange φ).map (scalar (t : R) X)) := by
  rw [baseChange_map, mapHom_scalar]
  exact scalar_isIso (IsLocalization.map_units S t) _

theorem isZero_loc_iff :
    IsZero ((baseChange φ).obj X) ↔ ∃ t : T, (t : R) ∈ Module.annihilator R X := by
  constructor
  · intro h
    have := isZero_iff.mp h
    obtain ⟨t, ht⟩ := of_unit_zero_loc_finite (X := X) S T LinearMap.id
      (fun x => @Subsingleton.elim _ this _ _)
    exact ⟨t, Module.mem_annihilator.mpr ht⟩
  · rintro ⟨t, ht⟩
    have := scalar_map_iso_loc (X := X) S T t
    rw [IsZero.iff_id_eq_zero, ← cancel_mono ((baseChange φ).map (scalar (t : R) X))]
    rw [Category.id_comp, zero_comp, scalar_eq_zero.mpr ht, (baseChange φ).map_zero]

theorem lift_loc_scalar (f : X.map φ ⟶ Y.map φ) :
    ∃ (g : X ⟶ Y) (t : T),
      (baseChange φ).map g = (baseChange φ).map (scalar (t : R) X) ≫ f := by
  obtain ⟨g, t, h⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule T (Y.unitLinear S)
    ((f.lin.restrictScalars R).comp (X.unitLinear S))
  refine ⟨ofLinear g, t, hom_ext (X.ext_unit φ _ ?_)⟩
  intro x
  simp
  exact LinearMap.congr_fun h x

theorem shrink_loc [IsNoetherianRing R] (X : Presented R) :
    ∃ (Y : Presented R) (i : Y ⟶ X), AdMono i ∧ IsIso ((baseChange φ).map i) ∧
      Function.Injective (Y.unit φ) := by
  let N := LinearMap.ker (X.unit φ)
  obtain ⟨t, ht⟩ := of_unit_zero_loc_finite S T N.subtype fun x => x.property
  obtain ⟨Y, e, i, he, hi, h⟩ := HasAllImages.factor (scalar (t : R) X)
  refine ⟨Y, i, hi, isIso_of_probe (hi.map (isExactFn_loc S T)).inj ?_, ?_⟩
  · apply Pepi.right (f := (baseChange φ).map e)
    rw [← Functor.map_comp, h]
    have := scalar_map_iso_loc (X := X) S T t
    exact Pepi.of_iso _
  · rw [injective_iff_map_eq_zero, he.surj.surjective.forall]
    intro x hx
    apply hi.inj.injective
    rw [map_zero, lin_lin, h, scalar_apply]
    refine ht ⟨x, ?_⟩
    change X.unit φ x = 0
    rw [← (IsLocalization.map_units S t).smul_left_cancel, smul_zero,
      ← map_smulₛₗ, ← scalar_apply, ← h, ← lin_lin, ← mapHom_unit, hx, map_zero]

omit T in
theorem torsionFree_of_unit_injective (h : Function.Injective (X.unit φ))
    (hy : IsZero ((baseChange φ).obj Y)) : Subsingleton (Y ⟶ X) := by
  constructor
  intro f g
  ext x
  apply h
  rw [← mapHom_unit, ← mapHom_unit, (hy.eq_of_src (mapHom φ f) (mapHom φ g))]

theorem lift_loc [IsNoetherianRing R]
    (f : (baseChange φ).obj X ⟶ (baseChange φ).obj Y) :
    ∃ (Z : Presented R) (i : Z ⟶ X) (g : Z ⟶ Y), AdMono i ∧ IsIso ((baseChange φ).map i) ∧
      (baseChange φ).map g = (baseChange φ).map i ≫ f := by
  obtain ⟨Z, i, hi, hi', hj⟩ := shrink_loc S T X
  obtain ⟨g, t, h⟩ := lift_loc_scalar S T ((baseChange φ).map i ≫ f)
  refine ⟨Z, scalar (t : R) Z ≫ i, g, AdMono.comp ?_ hi, ?_, ?_⟩
  · rw [adMono_iff]
    intro x y h
    apply hj
    rw [scalar_apply, scalar_apply] at h
    rw [← (IsLocalization.map_units S t).smul_left_cancel, ← map_smulₛₗ, ← map_smulₛₗ, h]
  · rw [Functor.map_comp]
    have := scalar_map_iso_loc (X := Z) S T t
    infer_instance
  · rw [h, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem essSurj_loc : (baseChange φ).EssSurj := by
  constructor
  intro M
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite T
    (Function.uncurry M.rel)
  choose a ha using show ∀ i j, ∃ x, φ x = φ t * M.rel i j from
    fun i j => by rw [← Algebra.smul_def]; exact ht (i, j)
  let X := ofRelations a
  let Y := X.map φ
  have h (i : Fin M.n) (j : Fin M.m) : Y.rel i j = φ t * M.rel i j := by
    unfold Y X
    erw [rel_map, rel_ofRelations, ha]
  refine ⟨X, ⟨(show Y ≅ M from {
    hom := ofLinear (Y.lift M.gen ?_)
    inv := ofLinear (M.lift Y.gen ?_)
    hom_inv_id := hom_ext (Y.ext_gen (by intro j; simp; erw [lift_gen, lift_gen]))
    inv_hom_id := hom_ext (M.ext_gen (by intro j; simp; erw [lift_gen, lift_gen]))
  })⟩⟩
  · intro i
    simp_rw [h, mul_smul, ← Finset.smul_sum]
    erw [M.rel_gen, smul_zero]
  · intro i
    rw [← (IsLocalization.map_units S t).smul_left_cancel, smul_zero, Finset.smul_sum]
    simp_rw [← mul_smul, ← h]
    exact Y.rel_gen i

theorem isLoc_baseChange [IsNoetherianRing R] :
    IsLoc (baseChange φ) where
  exact := isExactFn_loc S T
  essSurj := essSurj_loc S T
  lift := lift_loc S T
  free X := by
    obtain ⟨Y, i, hi, hi', hj⟩ := shrink_loc S T X
    exact ⟨Y, i, hi, hi', fun _ => torsionFree_of_unit_injective S hj⟩

end Loc

/-! ### Support -/

/-- The property of being supported on the closed set cut out by an ideal. -/
def supported (I : Ideal R) : ObjectProperty (Presented R) :=
  fun X => I ≤ (Module.annihilator R X).radical

theorem annihilated_le_supported (I : Ideal R) : annihilated I ≤ supported I :=
  fun _ h => LE.le.trans h Ideal.le_radical

theorem supported_anti : Antitone (supported (R := R)) :=
  fun _ _ h _ hX => h.trans hX

theorem supported_radical (I : Ideal R) : supported I.radical = supported I :=
  funext fun _ => propext Ideal.radical_le_radical_iff

theorem supported_closedSQ (I : Ideal R) : ClosedSQ (supported I) where
  zero h := annihilated_le_supported I _ ((annihilated_closedSQ I).zero h)
  sum b hx hy := by
    rw [supported, b.linEquiv.annihilator_eq, Module.annihilator_prod, Ideal.radical_inf]
    exact le_inf hx hy
  sub hf h := LE.le.trans h (Ideal.radical_mono
    (LinearMap.annihilator_le_of_injective _ hf.injective))
  quot hf h := LE.le.trans h (Ideal.radical_mono
    (LinearMap.annihilator_le_of_surjective _ hf.surjective))

def thickening (I : Ideal R) (n : ℕ) : ObjectProperty (Presented R) :=
  annihilated (I ^ (n + 1))

theorem thickening_zero (I : Ideal R) : thickening I 0 = annihilated I := by
  simp [thickening]

theorem thickening_mono (I : Ideal R) : Monotone (thickening I) :=
  fun _ _ h => annihilated_anti (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

theorem thickening_le_supported (I : Ideal R) (n : ℕ) : thickening I n ≤ supported I := by
  rw [← supported_radical, ← Ideal.radical_pow I (Nat.succ_ne_zero n), supported_radical]
  exact annihilated_le_supported _

theorem exists_thickening [IsNoetherianRing R] (I : Ideal R) (X : Presented R)
    (h : supported I X) : ∃ n, thickening I n X := by
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  exact ⟨n, (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn⟩

theorem supported_span_iff {r : R} :
    supported (Ideal.span {r}) X ↔ ∃ n : ℕ, r ^ n ∈ Module.annihilator R X :=
  Ideal.span_singleton_le_iff_mem _

variable (S)

theorem null_away (r : R) [Algebra R S] [IsLocalization.Away r S] :
    Null (baseChange (algebraMap R S)) = supported (Ideal.span {r}) := by
  funext X
  rw [Null, propext (isZero_loc_iff S (Submonoid.powers r)),
    propext supported_span_iff]
  simp [Subtype.exists, Submonoid.mem_powers_iff]

theorem directed_supported (T : Submonoid R) :
    Directed (· ≤ ·) (fun t : T => supported (Ideal.span {(t : R)})) :=
  fun t u => ⟨t * u, supported_anti (Ideal.span_singleton_le_iff_mem _ |>.mpr
      (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))),
    supported_anti (Ideal.span_singleton_le_iff_mem _ |>.mpr
      (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))⟩

theorem null_iff_exists_supported (T : Submonoid R) [Algebra R S] [IsLocalization T S] :
    Null (baseChange (algebraMap R S)) X ↔ ∃ t : T, supported (Ideal.span {(t : R)}) X := by
  rw [Null, isZero_loc_iff S T]
  simp only [supported_span_iff]
  exact ⟨by rintro ⟨t, h⟩; exact ⟨t, 1, by simpa using h⟩,
    by rintro ⟨t, n, h⟩; exact ⟨t ^ n, h⟩⟩

end
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Presented

/-! ### Nested subcategories -/

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

@[expose] public section

variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
variable {P Q : ObjectProperty C}

omit [Preadditive C] [Probes C] in
abbrev inside (P Q : ObjectProperty C) : ObjectProperty Q.FullSubcategory :=
  P.inverseImage Q.ι

omit [Preadditive C] [Probes C] in
theorem inside_mono {P' : ObjectProperty C} (h : P ≤ P') :
    inside P Q ≤ inside P' Q :=
  fun X => h X.obj

theorem ClosedExt.inside (h : ClosedExt P) (Q : ObjectProperty C) :
    ClosedExt (inside P Q) where
  zero z := h.zero (zero_full_iff.mp z)
  middle s := h.middle s.base

theorem ClosedSQ.inside (h : ClosedSQ P) (Q : ObjectProperty C) :
    ClosedSQ (inside P Q) where
  zero z := h.zero (zero_full_iff.mp z)
  sum b := h.sum (b.push Q.ι)
  sub {_ _ f} m := h.sub (f := f.hom) m
  quot {_ _ f} e := h.quot (f := f.hom) e

omit [Preadditive C] [Probes C] in
def nest (h : P ≤ Q) : P.FullSubcategory ⥤ (inside P Q).FullSubcategory :=
  (inside P Q).lift (ObjectProperty.ιOfLE h) (fun X => X.property)

set_option backward.isDefEq.respectTransparency false in
theorem nest_exactEquiv (h : P ≤ Q) : IsExactEquiv (nest h) where
  equiv := { full := by unfold nest; infer_instance
             faithful := by unfold nest; infer_instance
             essSurj := ⟨fun X => ⟨⟨X.obj.obj, X.property⟩, ⟨Iso.refl X⟩⟩⟩ }
  exact := (IsExactFn.ιOfLE h).lift _ _
  reflect s := (ses_full_iff ..).mpr s.base.base

theorem devissage_inside (h : P ≤ Q) (c : ClosedSQ P)
    (step : ∀ X, Q X → ∃ (A B : C) (f : A ⟶ X) (g : X ⟶ B),
      SES f g ∧ P A ∧ P B ∧ ∀ ⦃W : C⦄ (k : W ⟶ X), P W → k ≫ g = 0) :
    Devissage (inside P Q) where
  toClosedSQ := c.inside Q
  socle X := by
    obtain ⟨A, B, f, g, s, ha, hb, w⟩ := step X.obj X.property
    exact ⟨⟨A, h A ha⟩, ⟨B, h B hb⟩, ⟨f⟩, ⟨g⟩, (ses_full_iff ..).mpr s, ha, hb,
      fun _ k hp => Q.ι.map_injective (w k.hom hp)⟩

theorem resolves_inside (h : P ≤ Q) (c : ClosedExt P)
    (kernel : ∀ ⦃X Y Z⦄ {f : X ⟶ Y} {g : Y ⟶ Z}, SES f g → P Y → P Z → P X)
    (step : ∀ X, Q X → ∃ (A B : C) (f : A ⟶ B) (g : B ⟶ X), SES f g ∧ P A ∧ P B) :
    Resolves (inside P Q) where
  toClosedExt := c.inside Q
  kernel s := kernel s.base
  cover X := by
    obtain ⟨A, B, f, g, s, ha, hb⟩ := step X.obj X.property
    exact ⟨⟨A, h A ha⟩, ⟨B, h B hb⟩, ⟨f⟩, ⟨g⟩, (ses_full_iff ..).mpr s, ha, hb⟩

end

namespace Presented

@[expose] public section

variable {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
theorem thickening_closedSQ (I : Ideal R) (n : ℕ) : ClosedSQ (thickening I n) :=
  annihilated_closedSQ _

theorem thickening_devissage (I : Ideal R) (n : ℕ) :
    Devissage (inside (thickening I n) (thickening I (n + 1))) := by
  apply devissage_inside (thickening_mono I (Nat.le_succ n)) (thickening_closedSQ I n)
  intro X hx
  apply exists_ses_annihilated
  rw [← pow_add]
  exact thickening_mono I (show n + 1 ≤ n + 1 + n from Nat.le_add_right ..) X hx

instance (I : Ideal R) : IsExact (annihilated I).FullSubcategory :=
  (annihilated_closedSQ I).isExact
instance (I : Ideal R) : HasAllImages (annihilated I).FullSubcategory :=
  (annihilated_closedSQ I).hasAllImages
instance (I : Ideal R) : IsExact (supported I).FullSubcategory :=
  (supported_closedSQ I).isExact
instance (I : Ideal R) : HasAllImages (supported I).FullSubcategory :=
  (supported_closedSQ I).hasAllImages

instance (I : Ideal R) (n : ℕ) : IsExact (thickening I n).FullSubcategory :=
  (thickening_closedSQ I n).isExact
instance (I : Ideal R) (n : ℕ) : HasAllImages (thickening I n).FullSubcategory :=
  (thickening_closedSQ I n).hasAllImages

namespace QuotientBy

variable {I : Ideal R} {φ : R →+* S} (q : QuotientBy I φ)
variable {P : ObjectProperty (Presented R)} (h : annihilated I ≤ P)

def pushTo : Presented S ⥤ P.FullSubcategory :=
  P.lift q.push fun M => h _ (q.ann_push M)

theorem exact_push : IsExactFn q.push :=
  isExactFn_restrict ..

theorem exact_pushTo : IsExactFn (q.pushTo h) :=
  q.exact_push.lift _ _

theorem pushTo_equiv : IsExactEquiv (q.pushTo le_rfl) where
  equiv := {
    full := by
      have : q.push.Full := full_restrict φ q.fp q.surj
      unfold pushTo
      infer_instance
    faithful := by unfold pushTo push; infer_instance
    essSurj := by
      constructor
      intro X
      obtain ⟨M, ⟨e⟩⟩ := q.mem_essImage_push.mpr X.property
      exact ⟨M, ⟨ObjectProperty.isoMk _ e⟩⟩ }
  exact := q.exact_pushTo _
  reflect s := (ses_restrict ..).mp s.base

end QuotientBy

end
end Presented
end OAI.NumberTheory.Transcendence.MixedTate.KTheory
