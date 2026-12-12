module

public import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Smooth algebras are normal over a normal base

For a normal domain R, the stalks of smooth R-algebras are normal domains
(`normal_stalk_of_smooth`); smooth algebras themselves are integrally closed
in their total ring of fractions (`isIntegrallyClosed_of_smooth`). No
Noetherian hypothesis.

Reduction to localized étale algebras over polynomial rings, then to the
generic fiber via compatibility of relative integral closure with smooth base
change.
-/

public section

namespace OAI.NumberTheory.Transcendence.Shared

open TensorProduct

section BaseChange

variable (R S B : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [IsIntegrallyClosedIn R B]

private lemma iicBase [Module.Flat R S]
    (h : Function.Bijective (toIntegralClosure R S B)) :
    IsIntegrallyClosedIn S (S ⊗[R] B) := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨Algebra.TensorProduct.includeLeft_injective (S := R)
    (IsIntegralClosure.algebraMap_injective R R B), ?_⟩
  suffices Function.Surjective (algebraMap S (S ⊗[R] (integralClosure R B))) by
    intro x hx
    obtain ⟨z,hz⟩ := h.2 ⟨x,hx⟩
    obtain ⟨s,rfl⟩ := this z
    rw [AlgHom.commutes] at hz
    exact ⟨s, congrArg Subtype.val hz⟩
  intro z
  induction z with
  | add _ _ ix iy =>
    obtain ⟨_,rfl⟩ := ix
    obtain ⟨_,rfl⟩ := iy
    exact ⟨_, map_add ..⟩
  | tmul x y =>
    obtain ⟨r,hr⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp y.prop
    refine ⟨r • x, ?_⟩
    have ey : r • (1 : integralClosure R B) = y := by
      rw [Algebra.smul_def, mul_one]
      exact Subtype.ext hr
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      smul_tmul, ey]

theorem isIntegrallyClosedIn_baseChange_of_smooth [Algebra.Smooth R S] :
    IsIntegrallyClosedIn S (S ⊗[R] B) :=
  iicBase R S B toIntegralClosure_bijective_of_smooth

end BaseChange

theorem isIntegrallyClosed_mvPolynomial (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (σ : Type*) :
    IsIntegrallyClosed (MvPolynomial σ R) := by
  -- Polynomial generic fiber is normal even for infinitely many variables.
  let A := MvPolynomial σ R
  let K := FractionRing R
  let T := A ⊗[R] K
  let e : T ≃+* MvPolynomial σ K :=
    (Algebra.TensorProduct.comm R A K).toRingEquiv.trans (MvPolynomial.algebraTensorAlgEquiv R K).toRingEquiv
  have : IsDomain T := e.injective.isDomain e
  have : IsIntegrallyClosed T := IsIntegrallyClosed.of_equiv e.symm
  have : IsIntegrallyClosedIn A T := iicBase R A K toIntegralClosure_mvPolynomial_bijective
  have : FaithfulSMul A T :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsIntegralClosure.algebraMap_injective A A T)
  exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn A T

open Polynomial in
private lemma normal_of_localEmbedding
    (S T : Type*) [CommRing S] [IsLocalRing S] [CommRing T] [Algebra S T]
    [IsIntegrallyClosedIn S T]
    (h : ∀ x : T, ∃ y : T, x * y * x = x) : IsDomain S ∧ IsIntegrallyClosed S := by
  -- If a local ring embeds integrally closed in an absolutely flat ring, the latter
  -- has to be a field (no nontrivial idempotents).
  have inj := IsIntegralClosure.algebraMap_injective S S T
  have : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  have hf : IsField T := by
    refine ⟨⟨_,_,inj.ne zero_ne_one⟩, mul_comm, fun {x} hx => ?_⟩
    obtain ⟨y,e⟩ := h x
    have hi : IsIdempotentElem (x * y) := by rw [isIdempotentElem_iff, ← mul_assoc, e]
    have hm : IsIntegral S (x * y) := by
      refine ⟨X * (X - C 1), monic_X.mul (monic_X_sub_C _), ?_⟩
      simp [mul_sub, hi.eq]
    obtain ⟨s,hs⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hm
    have si : IsIdempotentElem s := inj (by rw [map_mul, hs, hi.eq])
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self s with u | u
    · have : s = 1 := u.mul_left_cancel (by rw [si.eq, mul_one])
      exact ⟨y, by rw [← hs, this, map_one]⟩
    · have : s = 0 := u.mul_left_cancel (by rw [mul_zero, sub_mul, one_mul, si.eq, sub_self])
      rw [← hs, this, map_zero, zero_mul] at e
      exact (hx e.symm).elim
  let := hf.toField
  exact ⟨inj.isDomain _, IsIntegrallyClosed.of_isIntegrallyClosedIn S T⟩

theorem normal_localized_etale
    (R A S : Type*) [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra A S]
    [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing S]
    [Algebra.Etale R A] (M : Submonoid A) [IsLocalization M S] :
    IsDomain S ∧ IsIntegrallyClosed S := by
  let K := FractionRing R
  let : Algebra R S := ((algebraMap A S).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A S := .of_algebraMap_eq' rfl
  have := IsLocalization.flat S M
  have := Module.Flat.trans R A S
  have : IsIntegrallyClosedIn S (S ⊗[R] K) := iicBase R S K <|
    toIntegralClosure_bijective_of_tower (S := A) toIntegralClosure_bijective_of_smooth
      (toIntegralClosure_bijective_of_isLocalization M)
  apply normal_of_localEmbedding S (S ⊗[R] K)
  have : Algebra.FormallyEtale A S := .of_isLocalization M
  have := Algebra.FormallyEtale.comp R A S
  have := Algebra.EssFiniteType.of_isLocalization S M
  have := Algebra.EssFiniteType.comp R A S
  obtain ⟨I,_,L,_,_,e,_⟩ := (Algebra.FormallyEtale.iff_exists_algEquiv_prod K (K ⊗[R] S)).mp
    (by infer_instance)
  let f := (Algebra.TensorProduct.comm R S K).toRingEquiv.trans e.toRingEquiv
  intro x
  refine ⟨f.symm (fun i => (f x i)⁻¹), f.injective ?_⟩
  rw [map_mul, map_mul, RingEquiv.apply_symm_apply]
  exact funext fun i => mul_inv_mul_cancel _

theorem normal_stalk_of_smoothAt
    (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {S : Type*} [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    (p : Ideal S) [p.IsPrime] [Algebra.IsSmoothAt R p] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  obtain ⟨f,hf,n,_,_,_⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
    (R := R) (p := p)
  have hi : Submonoid.powers f ≤ p.primeCompl := Submonoid.powers_le.mpr hf
  let φ : Localization.Away f →ₐ[S] Localization.AtPrime p :=
    IsLocalization.liftAlgHom (M := .powers f) (f := Algebra.ofId S _)
      (fun y => IsLocalization.map_units _ ⟨y.val, hi y.prop⟩)
  let := φ.toAlgebra
  have : IsScalarTower S (Localization.Away f) (Localization.AtPrime p) :=
    .of_algebraMap_eq' φ.comp_algebraMap.symm
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away f)
    (Localization.AtPrime p) _ _ hi
  have := isIntegrallyClosed_mvPolynomial R (Fin n)
  exact normal_localized_etale (MvPolynomial (Fin n) R) (Localization.Away f) _
    (p.primeCompl.map (algebraMap S _))

theorem normal_stalk_of_smooth
    (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {S : Type*} [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (p : Ideal S) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
  normal_stalk_of_smoothAt R p

/-- No domain hypothesis. -/
theorem isIntegrallyClosed_of_stalk
    (R : Type*) [CommRing R]
    (h : ∀ (m : Ideal R) [m.IsMaximal], IsIntegrallyClosed (Localization.AtPrime m)) :
    IsIntegrallyClosed R := by
  apply (isIntegrallyClosed_iff (FractionRing R)).mpr
  intro x hx
  obtain ⟨⟨n,d⟩,e⟩ := IsLocalization.surj (nonZeroDivisors R) x
  change x * algebraMap R _ d.val = algebraMap R _ n at e
  suffices d.val ∣ n by
    obtain ⟨c,rfl⟩ := this
    refine ⟨c, (IsLocalization.map_units _ d).mul_right_cancel ?_⟩
    rw [e, map_mul, mul_comm]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.mem_of_localization_maximal
  intro m _
  let A := Localization.AtPrime m
  let K := FractionRing A
  let f : FractionRing R →ₐ[R] K :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors R) (f := Algebra.ofId R K) fun y => by
      change IsUnit (algebraMap R K y.val)
      rw [IsScalarTower.algebraMap_apply R A K]
      exact IsLocalization.map_units (M := nonZeroDivisors A) K ⟨algebraMap R A y.val,
        IsLocalization.nonZeroDivisors_le_comap m.primeCompl A y.prop⟩
  have := h m
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((hx.map f).tower_top (A := A))
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  refine ⟨c, IsFractionRing.injective A K ?_⟩
  rw [map_mul, hc, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    ← f.commutes n, ← e, map_mul, f.commutes, mul_comm]

theorem isIntegrallyClosed_of_smooth
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [IsIntegrallyClosed R] [Algebra.Smooth R S] : IsIntegrallyClosed S :=
  isIntegrallyClosed_of_stalk S (fun p _ => (normal_stalk_of_smooth R p).2)

end OAI.NumberTheory.Transcendence.Shared
