module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular
public import OAI.NumberTheory.Transcendence.Geo.Smooth.PDSpec
public import Mathlib.RingTheory.Regular.Free
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Module.StablyFree.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.RegularSmooth
import OAI.NumberTheory.Transcendence.Shared.AffineDimension
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Projective dimension and regular local rings

* `Module.pdLE_of_regularLocal`: pd of a finite module ≤ dimension,
  by induction on dimension. Modding out by a regular parameter
  preserves pd of a syzygy.
* `IsRegularLocalRing.of_pdLE_residue` converse. If the residue field
  has finite pd and `R` is not a field, socle must vanish (else all
  finite pd modules are free: in a short presentation with free syzygy,
  syzygy inclusion stays injective after tensor with the residue field,
  as this field embeds into R). Pick a regular parameter x. Descend the
  hypothesis to R/x: the residue field splits off m/xm, with generator
  the class of x.
* `IsRegularLocalRing.isRegularRing` via pd.
* `IsRegularLocalRing.uniqueFactorizationMonoid`:
  invert a parameter, use localisation to obtain locally factorial;
  Pic vanishes via finite pd (the free resolutions over R imply
  projectives there stably free).
* Smooth corollaries, assembly of `SmoothPD`.
-/

@[expose] public section

universe u v

open CategoryTheory Function IsLocalRing

/-- Bound on projective dimension. -/
abbrev Module.PdLE (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M]
    [Module R M] (n : ℕ) : Prop :=
  HasProjectiveDimensionLE (ModuleCat.of R M) n

namespace Module

variable {R : Type u} [CommRing R]

variable {L M N : Type v} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {n : ℕ}

lemma PdLE.mono (h : PdLE R M n) {n'} (le : n ≤ n') : PdLE R M n' :=
  hasProjectiveDimensionLT_of_ge _ _ _ (Nat.succ_le_succ le)

lemma PdLE.retract (h : PdLE R M n) (f : L →ₗ[R] M) (g : M →ₗ[R] L) (hfg : LeftInverse g f) :
    PdLE R L n :=
  (Retract.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    (by ext; exact hfg _)).hasProjectiveDimensionLT _

variable [Small.{v} R]

lemma pdLE_zero : PdLE R M 0 ↔ Projective R M :=
  ((IsProjective.iff_projective M).trans (projective_iff_hasProjectiveDimensionLE_zero _)).symm

lemma pdLE_zero_iff_free [IsLocalRing R] [Module.Finite R M] :
    PdLE R M 0 ↔ Free R M := by
  rw [pdLE_zero]
  exact ⟨fun _ => free_of_flat_of_isLocalRing, fun _ => Projective.of_free⟩

lemma pdLE_shift [Projective R M] (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hf : Function.Injective f) (h : Function.Exact f g) (hg : Surjective g) (n : ℕ) :
    PdLE R N (n+1) ↔ PdLE R L n :=
  (ModuleCat.shortComplex_shortExact (.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    (by ext; exact h.apply_apply_eq_zero _)) h hf hg).hasProjectiveDimensionLT_X₃_iff _
    ((IsProjective.iff_projective M).mp inferInstance)

lemma pdLE_ker [Projective R M] (g : M →ₗ[R] N) (hg : Surjective g) (n : ℕ) :
    PdLE R N (n+1) ↔ PdLE R (LinearMap.ker g) n :=
  pdLE_shift _ g (Submodule.subtype_injective _) g.exact_subtype_ker_map hg n

variable {x : R}

omit [Small.{v} R] in
private lemma pdShiftRestrict {S : Type u} [CommRing S] [Small.{v} S]
    [Algebra R S] (hs : Surjective (algebraMap R S))
    [Module S L] [Module S M] [Module S N]
    [IsScalarTower R S L] [IsScalarTower R S M] [IsScalarTower R S N]
    [Projective S M] (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hf : Function.Injective f) (h : Function.Exact f g) (hg : Surjective g) (n : ℕ) :
    PdLE S N (n+1) ↔ PdLE S L n :=
  pdLE_shift (f.extendScalarsOfSurjective hs) (g.extendScalarsOfSurjective hs) hf h hg n

lemma pdLE_quotSMulTop_shift [Free R M] (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hf : Function.Injective f) (h : Function.Exact f g) (hg : Surjective g)
    (hx : IsSMulRegular N x) (n : ℕ) :
    PdLE (R ⧸ Ideal.span {x}) (QuotSMulTop x N) (n+1) ↔
      PdLE (R ⧸ Ideal.span {x}) (QuotSMulTop x L) n := by
  have he := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
    ((f.exact_zero_iff_injective L).mpr hf) h hx
  rw [map_zero, LinearMap.exact_zero_iff_injective] at he
  exact pdShiftRestrict Ideal.Quotient.mk_surjective
    (QuotSMulTop.map x f) (QuotSMulTop.map x g)
    he (QuotSMulTop.map_exact _ h hg) (QuotSMulTop.map_surjective _ hg) _

omit [Small.{v} R] in
lemma finite_quotSMulTop (x : R) [Module.Finite R M] :
    Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
  Module.Finite.of_restrictScalars_finite R _ _

/-- If x is regular on both R and M, PD descends unchanged modulo x. -/
lemma pdLE_quotSMulTop [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (hx : x ∈ maximalIdeal R) (hr : IsRegular x) (hm : IsSMulRegular M x) (n : ℕ) :
    PdLE (R ⧸ Ideal.span {x}) (QuotSMulTop x M) n ↔ PdLE R M n := by
  induction n generalizing M with
  | zero =>
    have := quotient_of_ne_top (Ideal.span {x})
      (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr hx))
    have := finite_quotSMulTop (M := M) x
    rw [pdLE_zero_iff_free, pdLE_zero_iff_free]
    have : FinitePresentation R M := finitePresentation_of_finite ..
    exact free_quotSMulTop_iff_free _ _ (maximalIdeal_le_jacobson _ hx) hm
  | succ n ih =>
    obtain ⟨P, _, _, _, _, g, hg⟩ := exists_finite_presentation R M
    refine (pdLE_quotSMulTop_shift _ _ (Submodule.subtype_injective _)
      g.exact_subtype_ker_map hg hm n).trans ?_
    exact (ih (IsSMulRegular.submodule _ _ hr.isSMulRegular)).trans (pdLE_ker g hg n).symm

open IsRegularLocalRing in
/-- Finite modules over a regular local ring have PD bounded by the dimension. -/
lemma pdLE_of_regularLocal [IsRegularLocalRing R] [Module.Finite R M] :
    PdLE R M (embeddingDim R) := by
  induction hn : embeddingDim R using Nat.strong_induction_on generalizing R M with
  | h n ih =>
    by_cases hf : IsField R
    · let := hf.toField
      exact PdLE.mono (pdLE_zero.mpr inferInstance) (Nat.zero_le n)
    obtain ⟨x, hx, hx', -⟩ := exists_parameter R hf
    have := isDomain R
    have hr : IsRegular x := IsRegular.of_ne_zero (by rintro rfl; exact hx' (Ideal.zero_mem _))
    have := quotient_singleton hx hx'
    have hd := embeddingDim_quotient_singleton x hx hx'
    rw [hn, add_comm] at hd
    obtain ⟨P, _, _, _, _, g, hg⟩ := exists_finite_presentation R M
    rw [hd]
    refine (pdLE_ker g hg _).mpr ((pdLE_quotSMulTop hx hr
      (IsSMulRegular.submodule _ _ hr.isSMulRegular) _).mp ?_)
    have := finite_quotSMulTop (M := LinearMap.ker g) x
    exact ih _ (hd ▸ Nat.lt_succ_self _) rfl

private lemma locFinite (P : ModuleCat.{v} R) [Module.Finite R P] (s : Submonoid R) :
    Module.Finite (Localization s) (P.localizedModule s) :=
  Module.Finite.of_isLocalizedModule s (P.localizedModuleMkLinearMap s)

lemma pdLE_of_regular [IsRegularRing R] [Module.Finite R M]
    (hn : ringKrullDim R ≤ n) : PdLE R M n := by
  apply (ModuleCat.hasProjectiveDimensionLE_iff_forall_maximalSpectrum _ _).mpr
  intro m
  set S := Localization.AtPrime m.asIdeal
  set N := (ModuleCat.of R M).localizedModule m.asIdeal.primeCompl
  change PdLE S N n
  have : Small.{v} S := small_of_surjective Localization.mkHom_surjective
  have : Module.Finite S N := locFinite (ModuleCat.of R M) _
  apply PdLE.mono pdLE_of_regularLocal
  have : (embeddingDim S : WithBot ℕ∞) ≤ n := by
    rw [← IsRegularLocalRing.dim_eq, IsLocalization.AtPrime.ringKrullDim_eq_height m.asIdeal]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans hn
  exact_mod_cast this

end Module

lemma IsRegularRing.of_smooth (k R : Type*) [Field k] [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] : IsRegularRing R := by
  have := Algebra.FiniteType.isNoetherianRing k R
  rw [isRegularRing_iff]
  intro p hp
  exact RingHom.FormallySmooth.isRegularLocalRing
    (RingHom.formallySmooth_algebraMap.mpr (Algebra.FormallySmooth.comp k R _))
    (RingHom.essFiniteType_algebraMap.mpr (Algebra.EssFiniteType.comp k R _))

lemma Module.exists_pdLE_of_smooth (k : Type*) (R : Type u) [Field k] [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] [Small.{v} R] :
    ∃ n, ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M], PdLE R M n := by
  have := IsRegularRing.of_smooth k R
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim R ≤ n := by
    have h := Algebra.FiniteType.ringKrullDim_lt_top k R
    generalize ringKrullDim R = d at *
    induction d with
    | bot => exact ⟨0, bot_le⟩
    | coe x =>
      induction x with
      | top => exact False.elim (lt_irrefl _ h)
      | coe n => exact ⟨n, by simp⟩
  exact ⟨n, fun _ _ _ _ => pdLE_of_regular hn⟩

lemma OAI.NumberTheory.Transcendence.SmoothPD.assemblyStep : OAI.NumberTheory.Transcendence.SmoothPD.{u} := by
  intro k _ R _ _ _ M _
  obtain ⟨n, h⟩ := Module.exists_pdLE_of_smooth.{u,u} k R
  exact ⟨n, h M⟩

namespace IsRegularLocalRing

open Module

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ}

/-- A module of finite PD is free if there is a nonzero socle. -/
lemma free_of_pdLE_socle {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (i : ResidueField R →ₗ[R] R) (hi : Function.Injective i) (h : PdLE R M n) :
    Module.Free R M := by
  induction n generalizing M with
  | zero => exact pdLE_zero_iff_free.mp h
  | succ n ih =>
    obtain ⟨P, _, _, _, _, g, hg⟩ := Module.exists_finite_presentation R M
    have := ih ((pdLE_ker g hg n).mp h)
    apply Module.free_of_lTensor_residueField_injective _ g hg g.exact_subtype_ker_map
    apply Function.Injective.of_comp (f := i.rTensor P)
    rw [← LinearMap.coe_comp, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.coe_comp]
    exact (Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)).comp
      (Flat.rTensor_preserves_injective_linearMap _ hi)

omit [IsNoetherianRing R] in
private lemma field_of_free [Module.Free R (ResidueField R)] : IsField R := by
  rw [isField_iff_maximalIdeal_eq, ← ker_residue]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R _)

private lemma parameter_of_pd (hd : PdLE R (ResidueField R) n) (hne : ¬ IsField R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ x ∈ nonZeroDivisors R := by
  have h : maximalIdeal R ∉ associatedPrimes R R := by
    intro hm
    obtain ⟨-, i, hi⟩ := (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp hm
    have := free_of_pdLE_socle i hi hd
    exact hne field_of_free
  obtain ⟨x, hx, hx', hx''⟩ := exists_jet_avoiding R hne _ (associatedPrimes.finite ..)
    (fun _ hp => hp.1) h
  refine ⟨x, hx, hx', ?_⟩
  by_contra hn
  change x ∈ ((nonZeroDivisors R : Set R)ᶜ) at hn
  rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors, Set.mem_iUnion₂] at hn
  obtain ⟨p, hp, hx⟩ := hn
  exact hx'' p hp hx

omit [IsNoetherianRing R] in
private lemma residue_retract {S : Type u} [CommRing S] [IsLocalRing S] [Algebra R S]
    (hs : Surjective (algebraMap R S))
    {M : Type u} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (h : PdLE S M n) (y : M) (ann : ∀ r ∈ maximalIdeal R, r • y = 0)
    (φ : M →ₗ[R] ResidueField R) (hφ : φ y = 1) :
    PdLE S (ResidueField S) n := by
  have := IsLocalHom.of_surjective _ hs
  let proj : M →ₗ[S] ResidueField S :=
    ((IsScalarTower.toAlgHom R (ResidueField R) (ResidueField S)).toLinearMap.comp
      φ).extendScalarsOfSurjective hs
  have one : proj y = 1 := by
    change algebraMap _ _ (φ y) = 1
    rw [hφ, map_one]
  let incl : ResidueField S →ₗ[S] M :=
    (maximalIdeal S).liftQ (LinearMap.toSpanSingleton S M y) (by
      rw [← map_maximalIdeal_of_surjective _ hs]
      intro s hs'
      obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hs).mp hs'
      exact LinearMap.mem_ker.mpr ((algebraMap_smul S r y).trans (ann _ hr)))
  apply h.retract incl proj
  intro a
  obtain ⟨s, rfl⟩ := residue_surjective a
  change proj (s • y) = _
  rw [map_smul, one, Algebra.smul_def, mul_one]
  rfl

open scoped Pointwise in
private lemma pd_descent (hd : PdLE R (ResidueField R) (n+1))
    (x : maximalIdeal R) (hx : (x : R) ∉ maximalIdeal R ^ 2)
    (hr : IsRegular (x : R)) [IsLocalRing (R ⧸ Ideal.span {(x : R)})] :
    PdLE (R ⧸ Ideal.span {(x : R)}) (ResidueField (R ⧸ Ideal.span {(x : R)})) n := by
  let m := maximalIdeal R
  have hm : PdLE R m n :=
    (pdLE_shift m.subtype m.mkQ m.subtype_injective (LinearMap.exact_subtype_mkQ m)
      m.mkQ_surjective n).mp hd
  have h := (pdLE_quotSMulTop x.2 hr hr.isSMulRegular n).mpr hm
  have hx' : (m.toCotangent x : CotangentSpace R) ≠ 0 :=
    mt (m.toCotangent_eq_zero x).mp hx
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one (ResidueField R) hx'
  let p := (x : R) • (⊤ : Submodule R m)
  let g : m →ₗ[R] ResidueField R := (d.restrictScalars R).comp m.toCotangent
  have hp : p ≤ LinearMap.ker g := by
    rintro _ ⟨y, -, rfl⟩
    change g ((x : R) • y) = 0
    rw [map_smul, Algebra.smul_def, ResidueField.algebraMap_eq,
      (residue_eq_zero_iff _).mpr x.2, zero_mul]
  refine residue_retract Ideal.Quotient.mk_surjective h (p.mkQ x) ?_ (p.liftQ g hp) hd
  intro r hr
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨⟨r,hr⟩, trivial, Subtype.ext (mul_comm _ _)⟩

/-- Finite PD of the residue field implies regularity. -/
lemma of_pdLE_residue (h : PdLE R (ResidueField R) n) : IsRegularLocalRing R := by
  induction n generalizing R with
  | zero =>
    have := pdLE_zero_iff_free.mp h
    let := (field_of_free (R := R)).toField
    infer_instance
  | succ n ih =>
    by_cases hf : IsField R
    · let := hf.toField
      infer_instance
    obtain ⟨x, hx, hx', hr⟩ := parameter_of_pd h hf
    have := quotient_of_ne_top (Ideal.span {x})
      (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).mpr hx))
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      ih (pd_descent h ⟨x, hx⟩ hx' (isRegular_iff_mem_nonZeroDivisors.mpr hr))
    exact of_quotient_singleton hr

end IsRegularLocalRing

open scoped TensorProduct

lemma IsLocalization.isEpi {R : Type*} [CommSemiring R] (p : Submonoid R)
    (A : Type*) [CommSemiring A] [Algebra R A] [IsLocalization p A] :
    Algebra.IsEpi R A := by
  have h : (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A) =
      Algebra.TensorProduct.includeLeft :=
    IsLocalization.algHom_ext p (Subsingleton.elim ..)
  exact (Algebra.isEpi_iff_forall_one_tmul_eq R A).mpr (DFunLike.congr_fun h)

namespace Module

private def PDStable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  PdLE R M n ∧ (Projective R M → IsStablyFree R M)

variable {R L M N : Type u} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}

private lemma PDStable.equiv (h : PDStable R M n) (e : M ≃ₗ[R] N) :
    PDStable R N n := by
  refine ⟨h.1.retract e.symm e (fun _ => e.apply_symm_apply _), fun _ => ?_⟩
  have := h.2 (Projective.of_equiv e.symm)
  exact IsStablyFree.equiv e

private lemma PDStable.step (h : PDStable R L n) [Free R M] [Module.Finite R L]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hf : Function.Injective f) (he : Function.Exact f g) (hg : Surjective g) :
    PDStable R N (n+1) := by
  refine ⟨(pdLE_shift f g hf he hg n).mpr h.1, fun hp => ?_⟩
  have := h.2 (pdLE_zero.mp ((pdLE_shift f g hf he hg 0).mp
    ((pdLE_zero.mpr hp).mono (Nat.zero_le _))))
  obtain ⟨i, hi⟩ := projective_lifting_property g LinearMap.id hg
  obtain ⟨e, _⟩ := he.splitSurjectiveEquiv hf ⟨i,hi⟩
  obtain ⟨P, _, _, _, _, _⟩ := IsStablyFree.exist_free_prod R L
  have : Free R (N × L × P) :=
    Free.of_equiv ((LinearEquiv.prodCongr (e ≪≫ₗ LinearEquiv.prodComm _ _ _) (.refl R P)) ≪≫ₗ
      LinearEquiv.prodAssoc ..)
  exact IsStablyFree.of_free_prod R N (L × P)

private lemma stableBaseChange (A : Type u) [CommRing A] [Algebra R A] [Flat R A]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R N]
    (h : PdLE R N n) : PDStable A (A ⊗[R] N) n := by
  induction n generalizing N with
  | zero =>
    have := pdLE_zero_iff_free.mp h
    exact ⟨pdLE_zero.mpr inferInstance, fun _ => inferInstance⟩
  | succ n ih =>
    obtain ⟨P, _, _, _, _, g, hg⟩ := exists_finite_presentation R N
    exact (ih ((pdLE_ker g hg n).mp h)).step
      ((LinearMap.ker g).subtype.baseChange A) (g.baseChange A)
      (Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))
      (Flat.lTensor_exact A g.exact_subtype_ker_map)
      (LinearMap.lTensor_surjective A hg)

end Module

namespace IsRegularLocalRing

open Module

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [IsRegularLocalRing R]

section
variable [Flat R A] [Algebra.IsEpi R A]
variable (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]

private lemma flat_epi : PDStable A M (embeddingDim R) := by
  let := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := ⟨fun r a x => by
    change _ = (algebraMap R A r) • a • x
    rw [Algebra.smul_def, mul_smul]⟩
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := A) (M := M))
  let P := Submodule.span R (s : Set M)
  have : Module.Finite R P :=
    Module.Finite.iff_fg.mpr ⟨s,rfl⟩
  exact (stableBaseChange (N := P) A pdLE_of_regularLocal).equiv
    (Submodule.tensorSpanEquivSpan R A _ ≪≫ₗ LinearEquiv.ofEq _ _ hs ≪≫ₗ Submodule.topEquiv)

lemma flat_epi_pdLE : PdLE A M (embeddingDim R) :=
  (flat_epi R A M).1

include R in
lemma flat_epi_isStablyFree [Module.Projective A M] : IsStablyFree A M :=
  (flat_epi R A M).2 inferInstance

end

lemma localization (p : Submonoid R) [IsLocalization p A] [IsLocalRing A] :
    IsRegularLocalRing A :=
  have := IsLocalization.isEpi p A
  have := IsLocalization.flat A p
  have := IsLocalization.isNoetherianRing p A inferInstance
  of_pdLE_residue (flat_epi_pdLE R A (ResidueField A))

lemma isRegularRing : IsRegularRing R := by
  rw [isRegularRing_iff]
  intro p hp
  exact localization R _ p.primeCompl

end IsRegularLocalRing

open TensorProduct

namespace Module

variable {R : Type*} [CommRing R]
    {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]

private lemma dual_tensor_nat (f : M →ₗ[R] P) (x : Dual R P ⊗[R] N) :
    dualTensorHom R M N (f.dualMap.rTensor N x) =
      dualTensorHom R P N x ∘ₗ f := by
  induction x with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, LinearMap.add_comp]
  | tmul => rfl

variable (N) in
private lemma dual_tensor_retract (i : M →ₗ[R] P) (j : P →ₗ[R] M) (h : j ∘ₗ i = LinearMap.id)
    (hb : Bijective (dualTensorHom R P N)) : Bijective (dualTensorHom R M N) := by
  constructor
  · have hh : i.dualMap ∘ₗ j.dualMap = LinearMap.id := by
      change (j ∘ₗ i).dualMap = _
      rw [h]; rfl
    have hi : LeftInverse (i.dualMap.rTensor N) (j.dualMap.rTensor N) := by
      intro x
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hh, LinearMap.rTensor_id]
      rfl
    intro x y he
    apply hi.injective
    apply hb.1
    rw [dual_tensor_nat, dual_tensor_nat, he]
  · intro f
    obtain ⟨y,hy⟩ := hb.2 (f ∘ₗ j)
    refine ⟨i.dualMap.rTensor N y, ?_⟩
    rw [dual_tensor_nat, hy, LinearMap.comp_assoc, h, LinearMap.comp_id]

variable (R M N) in
/-- The canonical map M* ⊗ N → Hom(M,N) is bijective when M is finite projective. -/
lemma bijective_dualTensorHom [Projective R M] [Module.Finite R M] :
    Bijective (dualTensorHom R M N) := by
  obtain ⟨n,j,hj⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i,h⟩ := projective_lifting_property j LinearMap.id hj
  exact dual_tensor_retract N i j h (dualTensorHomEquiv R _ N).bijective

end Module

namespace Ideal

variable {R : Type*} [CommRing R]

lemma module_invertible_of_projective [IsDomain R]
    (I : Ideal R) [Module.Finite R I] [Module.Projective R I] (hI : I ≠ ⊥) :
    Module.Invertible R I := by
  have hi : Function.Injective (LinearMap.lsmul R I) := by
    obtain ⟨x,hx,hx'⟩ := I.ne_bot_iff.mp hI
    intro a b he
    have e := DFunLike.congr_fun he (⟨x,hx⟩ : I)
    exact mul_right_cancel₀ hx' (congrArg Subtype.val e)
  have h : LinearMap.lsmul R I ∘ₗ contractLeft R I = dualTensorHom R I I := by
    ext φ x y
    have hxy : (y : R) • x = (x : R) • y := Subtype.ext (mul_comm _ _)
    have e := congrArg φ hxy
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      mul_comm (x : R)] at e
    exact e
  have hb := Module.bijective_dualTensorHom R I I
  rw [← h, LinearMap.coe_comp] at hb
  refine ⟨hb.1.of_comp, fun x => ?_⟩
  obtain ⟨y,hy⟩ := hb.2 (LinearMap.lsmul R I x)
  exact ⟨y,hi hy⟩

lemma free_of_isPrincipal [IsDomain R] (I : Ideal R) (h : I.IsPrincipal) :
    Module.Free R I := by
  by_cases e : I = ⊥
  · subst I
    exact Module.Free.of_subsingleton _ _
  exact Module.Free.of_equiv (isoBaseOfIsPrincipal e)

lemma isPrincipal_of_free [IsDomain R] (I : Ideal R) (h : Module.Free R I) :
    I.IsPrincipal := by
  apply I.rank_le_one_iff_isPrincipal.mp
  exact I.rank_le.trans (by simp)

lemma projective_of_locally_isPrincipal [IsDomain R] (I : Ideal R)
    [Module.FinitePresentation R I]
    (h : ∀ p : Ideal R, [p.IsMaximal] →
      (I.map (algebraMap R (Localization.AtPrime p))).IsPrincipal) :
    Module.Projective R I := by
  refine Module.projective_of_localization_maximal'
    (fun p _ => Localization.AtPrime p)
    (fun p _ => I.map (algebraMap R (Localization.AtPrime p)))
    (fun p _ => Algebra.idealMap _ I) ?_
  intro p hp
  have := free_of_isPrincipal _ (h p)
  infer_instance

lemma projective_of_height_eq_one [IsDomain R] [IsNoetherianRing R]
    (h : ∀ p : Ideal R, [p.IsMaximal] → UniqueFactorizationMonoid (Localization.AtPrime p))
    (P : Ideal R) [hP : P.IsPrime] (h₁ : P.height = 1) : Module.Projective R P := by
  have := Module.finitePresentation_of_finite R P
  apply projective_of_locally_isPrincipal
  intro p hp
  have := h p
  by_cases hd : Disjoint (p.primeCompl : Set R) P
  · have := IsLocalization.isPrime_of_isPrime_disjoint
      p.primeCompl (Localization.AtPrime p) P hP hd
    apply UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    rw [← IsLocalization.height_under p.primeCompl,
      IsLocalization.under_map_of_isPrime_disjoint _ _ hP hd, h₁]
  · obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp hd
    rw [eq_top_of_isUnit_mem _ (mem_map_of_mem _ hx')
      (IsLocalization.map_units _ (⟨x,hx⟩ : p.primeCompl))]
    exact top_isPrincipal

end Ideal

/-- Locally factorial and trivial Picard imply factorial. -/
lemma UniqueFactorizationMonoid.of_pic (R : Type*) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Subsingleton (CommRing.Pic R)]
    (h : ∀ p : Ideal R, [p.IsMaximal] → UniqueFactorizationMonoid (Localization.AtPrime p)) :
    UniqueFactorizationMonoid R := by
  apply of_forall_isPrincipal_of_height_eq_one
  intro P hP h₁
  have := Ideal.projective_of_height_eq_one h P h₁
  have := P.module_invertible_of_projective (P.ne_bot_of_height_eq_one h₁)
  exact P.isPrincipal_of_free (CommRing.Pic.subsingleton_iff.mp inferInstance _ ‹_›)

namespace IsRegularLocalRing

variable (R : Type u) [CommRing R] [IsRegularLocalRing R]

include R in
lemma subsingleton_pic (A : Type u) [CommRing A] [Algebra R A] [Algebra.IsEpi R A]
    [Module.Flat R A] : Subsingleton (CommRing.Pic A) := by
  rw [CommRing.Pic.subsingleton_iff]
  intro M _ _ h
  have := flat_epi_isStablyFree R A M
  exact Module.free_of_isStablyFree_of_invertible A M

lemma prime_of_parameter (x : R) (hx : x ∈ maximalIdeal R)
    (hx' : x ∉ maximalIdeal R ^ 2) : Prime x := by
  have h0 : x ≠ 0 := by rintro rfl; exact hx' (Ideal.zero_mem _)
  have := quotient_singleton hx hx'
  have := isDomain (R ⧸ Ideal.span {x})
  apply (Ideal.span_singleton_prime h0).mp
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

/-- Regular local rings are factorial. -/
lemma uniqueFactorizationMonoid : UniqueFactorizationMonoid R := by
  induction hn : embeddingDim R using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases hf : IsField R
    · let := hf.toField
      infer_instance
    obtain ⟨x, hx, hx', -⟩ := exists_parameter R hf
    have := isDomain R
    have xp := prime_of_parameter R x hx hx'
    rw [UniqueFactorizationMonoid.iff_localizationAway_of_prime xp]
    let A := Localization.Away x
    have := IsLocalization.Away.isDomain A xp.ne_zero
    have := IsLocalization.isEpi (Submonoid.powers x) A
    have := subsingleton_pic R A
    apply UniqueFactorizationMonoid.of_pic A
    intro p hp
    let P := p.comap (algebraMap R A)
    have hlt : P < maximalIdeal R := by
      refine lt_of_le_not_ge (le_maximalIdeal Ideal.IsPrime.ne_top') (fun he => ?_)
      exact hp.ne_top (p.eq_top_of_isUnit_mem (he hx)
        (IsLocalization.map_units A (⟨x, Submonoid.mem_powers _⟩ : Submonoid.powers x)))
    let B := Localization.AtPrime p
    have : IsLocalization.AtPrime B P := inferInstance
    have := localization R B P.primeCompl
    refine ih _ ?_ B rfl
    rw [← hn]
    suffices (embeddingDim B : WithBot ℕ∞) < embeddingDim R by exact_mod_cast this
    rw [← dim_eq, ← dim_eq, IsLocalization.AtPrime.ringKrullDim_eq_height P]
    exact (WithBot.coe_lt_coe.mpr (Ideal.height_strict_mono_of_isPrime hlt)).trans_le
      Ideal.height_le_ringKrullDim_of_isPrime

end IsRegularLocalRing
