module

public import OAI.NumberTheory.Transcendence.Eff.MvRelations
public import OAI.NumberTheory.Transcendence.Eff.EliminateSpec
public import OAI.NumberTheory.Transcendence.Eff.Algebraic

import OAI.NumberTheory.Transcendence.Shared.Smooth
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nullstellensatz

/-!
# Vanishing ideal algorithm

Given polynomial equations with algebraic coefficients, compute
generators of the ideal over a specified coefficient subfield K of
polynomial relations holding on the complex solution set (or the
solution set projected to some chosen coordinates). K can be any
number field or all of Qbar. See `EliminateSpec`.

* `Radicals.can_radical`: compute ideal radicals in polynomial rings
  over enumerable characteristic-zero fields with field operations
  and decidable equality. No factorization oracle required: radicality
  admits positive certificates via contractions from smooth quotients
  (by generic smoothness). Thus search: an ideal is √I iff radical,
  containing I and contained in √I (all semidecidable).
* `Descent.descend`: compute contraction to K[x] of √I where I is
  given over an algebraic closure L of K. Assumes both fields enumerable
  with operations and equality, char zero, effective K → L and minpoly.
  Lift the system to K by finding z ∈ L and an ideal J over K in one
  additional variable y containing the minimal polynomial of z applied
  to y, such that substituting z for y gives I. Possible via primitive
  element. By conjugacy and Nullstellensatz, the desired ideal is then
  also the contraction of √J.
* `Eliminate.assemblyStep`: by Nullstellensatz, the vanishing ideal
  over K is directly obtained this way; then effective elimination.

Effective tools like elimination and smoothness tests are imported
mainly from `MvRelations`. Ideals are represented by finite lists of
generators as usual.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open MvPolynomial

namespace Radicals

variable {K σ : Type*} [Field K] [CharZero K] [Finite σ]

/-- A contraction from a smooth quotient in one extra variable. -/
def regularWitness (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ J : Ideal (MvPolynomial (Option σ) K),
    Algebra.FormallySmooth K (MvPolynomial (Option σ) K ⧸ J) ∧
    J.comap (rename some) = I

omit [CharZero K] in
theorem radical_of_regularWitness {I : Ideal (MvPolynomial σ K)}
    (h : regularWitness I) : I.IsRadical := by
  obtain ⟨J, h, rfl⟩ := h
  apply Ideal.IsRadical.comap
  rw [Ideal.isRadical_iff_quotient_reduced]
  have : Algebra.Smooth K (MvPolynomial (Option σ) K ⧸ J) :=
    ⟨h, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact isReduced_of_smooth K _

theorem regularWitness_of_prime (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    regularWitness I := by
  let A := MvPolynomial σ K ⧸ I
  have : Algebra.FinitePresentation K A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨p, hp⟩ := nonempty_smoothLocus (algebraMap K A).injective
  have : Algebra.IsSmoothAt K p.asIdeal := hp
  obtain ⟨f, hf, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K p.asIdeal
  let B := Localization.Away f
  have inj : Function.Injective (algebraMap A B) :=
    IsLocalization.injective _ (M := Submonoid.powers f) (by
      rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n (fun e => hf (by simp [e]))))
  let g := (IsScalarTower.toAlgHom K A B).comp (Ideal.Quotient.mkₐ K I)
  let F := aeval (R := K) fun
    | none => IsLocalization.Away.invSelf f
    | some i => g (X i)
  have cmp : F.comp (rename some) = g := by ext; simp [F]
  have sur : Function.Surjective F := by
    intro z
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨rename some x * X none ^ n, ?_⟩
    change _ = g x at ha
    rw [map_mul, map_pow, ← AlgHom.comp_apply, cmp, ← ha, mul_assoc, ← mul_pow]
    rw [show F (X none) = IsLocalization.Away.invSelf f from aeval_X _ _,
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  refine ⟨RingHom.ker F, ?_, ?_⟩
  · exact (Algebra.FormallySmooth.iff_of_equiv
      (Ideal.quotientKerAlgEquivOfSurjective sur)).mpr inferInstance
  · ext x
    rw [Ideal.mem_comap, RingHom.mem_ker, ← AlgHom.comp_apply, cmp]
    exact (map_eq_zero_iff (algebraMap A B) inj).trans Ideal.Quotient.eq_zero_iff_mem

/-- A radical ideal is a finite intersection of ideals obtained by
contraction from a smooth quotient. -/
theorem radical_criterion (I : Ideal (MvPolynomial σ K)) :
    I.IsRadical ↔
    ∃ s : Finset (Ideal (MvPolynomial σ K)),
      (∀ J ∈ s, regularWitness J) ∧ s.inf id = I := by
  constructor
  · intro h
    have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    refine ⟨fin.toFinset, fun J hJ => ?_, ?_⟩
    · have := (fin.mem_toFinset.mp hJ).1.1
      exact regularWitness_of_prime J
    · rw [Finset.inf_id_eq_sInf, fin.coe_toFinset, Ideal.sInf_minimalPrimes, h.radical]
  · rintro ⟨s, h, rfl⟩
    refine Finset.le_inf fun J hj => ?_
    exact (Ideal.radical_mono (Finset.inf_le (f := id) hj)).trans
      (radical_of_regularWitness (h J hj))

open scoped Relations

local macro "RAD " K:ident σ:ident ", " b:term : term =>
  `(ALL ($K:ident : Type*) [Field $K] [CharZero $K] [ERep $K]
      ($σ:ident : Type*) [Finite $σ] [ERep $σ],
    enumField $K ⟶ₑ finData $σ ⟶ₑ $b)

theorem semi_radical :
    Can (RAD K σ, INPUT I : Ideal (MvPolynomial σ K), semi I.IsRadical) := by
  simp only [radical_criterion, regularWitness]
  eff

theorem semi_le_radical :
    Can (ALL (R : Type*) [CommRing R] [ERep R], enumRing R ⟶ₑ
      INPUT I J : Ideal R, semi (I ≤ J.radical)) := by
  eff_intro' R I J
  eff_apply SubmoduleEff.le
  · eff
  · simp only [Ideal.mem_radical_iff]
    eff

@[effect] theorem can_radical :
    Can (RAD K σ, INPUT I : Ideal (MvPolynomial σ K), getE I.radical) := by
  eff_intro' K σ I
  eff_obtain J h : FIND J, I ≤ J ∧ J.IsRadical ∧ J ≤ I.radical
  · eff_search
    · exact ⟨I.radical, Ideal.le_radical, I.radical_isRadical, le_rfl⟩
    · eff
    · eff [semi_radical, semi_le_radical]
  eff_via J
  · eff
  · exact le_antisymm h.2.2 ((Ideal.radical_mono h.1).trans h.2.1)

@[effect] theorem can_isRadical :
    Can (RAD K σ, INPUT I : Ideal (MvPolynomial σ K), getE I.IsRadical) := by
  unfold Ideal.IsRadical
  eff

end Radicals

namespace Descent

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]

/-- Substitute z for the extra variable. -/
def plug (K : Type*) [Field K] [Algebra K L] (z : L) :
    MvPolynomial (Option σ) K →ₐ[K] MvPolynomial σ L :=
  aeval (fun
    | none => C z
    | some i => X i)

/-- Minimal polynomial relation on the extra variable. -/
def equation (K : Type*) [Field K] [Algebra K L] (z : L) : MvPolynomial (Option σ) K :=
  Polynomial.aeval (X none) (minpoly K z)

theorem plug_equation (z : L) :
    plug (σ := σ) K z (equation K z) = 0 := by
  rw [equation, ← Polynomial.aeval_algHom_apply]
  rw [plug, aeval_X]
  change Polynomial.aeval (algebraMap L (MvPolynomial σ L) z) (minpoly K z) = 0
  rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]

theorem comap_plug [Finite σ] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (z : L) (J : Ideal (MvPolynomial (Option σ) K)) (eqn : equation K z ∈ J) :
    (J.map (plug K z)).radical.comap (plug K z) = J.radical := by
  rw [Ideal.comap_radical]
  apply le_antisymm _ (Ideal.radical_mono (Ideal.le_comap_map ..))
  rw [Ideal.radical_le_radical_iff,
    ← vanishingIdeal_zeroLocus_eq_radical (K := L)]
  intro p hp
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  rw [mem_zeroLocus_iff] at hx
  have root : x none ∈ (minpoly K z).aroots L := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral z), ?_⟩
    have := hx _ eqn
    rwa [equation, ← Polynomial.aeval_algHom_apply, aeval_X] at this
  have : IsAlgClosure K L := ⟨inferInstance, inferInstance⟩
  obtain ⟨e, he⟩ := (Extension.conj_iff z _).mp root
  -- Extend the point through plug.
  let F := aevalTower e.toAlgHom (x ∘ some)
  have cmp : F.comp (plug K z) = aeval x := by
    apply algHom_ext
    rintro (_ | i)
    · rw [AlgHom.comp_apply, plug, aeval_X, aeval_X, aevalTower_C]
      exact he
    · rw [AlgHom.comp_apply, plug, aeval_X, aeval_X, aevalTower_X]
      rfl
  have le : J.map (plug K z) ≤ RingHom.ker F := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    change F.comp (plug K z) q = 0
    rw [cmp]
    exact hx q hq
  rw [← cmp]
  exact le hp

open IntermediateField

theorem mem_plug_range (z : L) (hz : IsIntegral K z) (p : MvPolynomial σ L)
    (h : ∀ x ∈ p.coeffs, x ∈ K⟮z⟯) :
    p ∈ (plug K z).range := by
  rw [p.as_sum]
  apply Subalgebra.sum_mem
  intro v hv
  rw [monomial_eq]
  apply mul_mem
  · obtain ⟨q, eq⟩ := (Extension.mem_simple hz).mp
      (h _ (mem_coeffs_iff.mpr ⟨v, hv, rfl⟩))
    apply (AlgHom.mem_range _).mpr
    refine ⟨Polynomial.aeval (X none) q, ?_⟩
    rw [← Polynomial.aeval_algHom_apply, plug, aeval_X, ← eq]
    exact Polynomial.aeval_algebraMap_apply _ z q
  · apply Subalgebra.prod_mem
    intro i _
    exact pow_mem (show X i ∈ (plug K z).range from
      (AlgHom.mem_range _).mpr ⟨X (some i), by rw [plug, aeval_X]⟩) _

theorem exists_ideal [Finite σ] [Algebra.IsSeparable K L]
    (I : Ideal (MvPolynomial σ L)) :
    ∃ z : L, ∃ J : Ideal (MvPolynomial (Option σ) K),
      equation K z ∈ J ∧ J.map (plug K z) = I := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let t := s.biUnion coeffs
  have : FiniteDimensional K (adjoin K (t : Set L)) :=
    finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨z, hz⟩ := Extension.primitive_subfield (adjoin K (t : Set L))
  refine ⟨z, I.comap (plug K z), ?_, le_antisymm (Ideal.map_comap_le) ?_⟩
  · rw [Ideal.mem_comap, plug_equation]
    exact zero_mem _
  · conv_lhs => rw [← hs]
    apply Submodule.span_le.mpr
    intro p hp
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp (mem_plug_range (K := K) z
      (Algebra.IsIntegral.isIntegral z) p (by
        rw [hz]
        exact fun x hx => subset_adjoin K _ (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)))
    apply Ideal.mem_map_of_mem
    rw [Ideal.mem_comap, ← hs]
    exact Submodule.subset_span hp

open scoped Relations

local macro "DESC " K:ident L:ident σ:ident ", " b:term : term =>
  `(ALL ($K:ident : Type*) ($L:ident : Type*) [Field $K] [Field $L]
      [CharZero $K] [Algebra $K $L] [Algebra.IsAlgebraic $K $L] [IsAlgClosed $L]
      [ERep $K] [ERep $L] ($σ:ident : Type*) [ERep $σ] [Finite $σ],
    enumField $K ⟶ₑ enumField $L ⟶ₑ getE (algebraMap $K $L) ⟶ₑ
    getE (fun z : $L => minpoly $K z) ⟶ₑ finData $σ ⟶ₑ $b)

theorem descend :
    Can (DESC K L σ, INPUT I : Ideal (MvPolynomial σ L),
      getE (I.radical.comap (map (algebraMap K L)))) := by
  eff_intro' K L σ I
  eff_have : getE (algebraMap K (MvPolynomial σ L))
  · rw [IsScalarTower.algebraMap_eq K L]
    eff
  eff_have : INPUT z : L, getE (plug (σ := σ) K z)
  · eff_expand plug
    eff
  eff_obtain zj h : FIND zj : L × Ideal (MvPolynomial (Option σ) K),
    equation K zj.1 ∈ zj.2 ∧ zj.2.map (plug K zj.1) = I
  · eff_search
    · obtain ⟨z, J, h⟩ := exists_ideal (K := K) I
      exact ⟨⟨z, J⟩, h⟩
    · eff
    · unfold equation
      eff
  eff_via zj.2.radical.comap (rename some)
  · eff
  · rw [← comap_plug zj.1 zj.2 h.1, h.2]
    have cmp : map (σ := σ) (algebraMap K L) =
        ((plug K zj.1).comp (rename some)).toRingHom := by
      ext <;> simp [plug]
    rw [cmp]
    rfl

end Descent

private theorem vanIdeal_eq {K : IntermediateField ℚ ℂ}
    [Algebra K qbar] [IsScalarTower K qbar ℂ]
    {ι κ : Type} [Finite κ] (ps : List (MvPolynomial κ qbar)) (f : ι → κ) :
    vanIdeal K ((fun x => x ∘ f) '' {x : κ → ℂ | ∀ p ∈ ps, aeval x p = 0}) =
    ((Ideal.span {p | p ∈ ps}).radical.comap
      (map (algebraMap K qbar))).comap (rename f) := by
  ext p
  rw [mem_vanIdeal, Set.forall_mem_image, Ideal.mem_comap, Ideal.mem_comap,
    ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span, mem_vanishingIdeal_iff]
  simp only [aeval_map_algebraMap, aeval_rename, Set.mem_ofPred_eq]

open scoped Relations


theorem Eliminate.assemblyStep [GQOrbit] : Eliminate := by
  constructor
  eff_intro' K ι κ +c ps f
  let := (IntermediateField.inclusion c.can.le_qbar_of_coeffData).toRingHom.toAlgebra
  have : IsScalarTower K qbar ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic K qbar :=
    ⟨fun _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) _).tower_top K⟩
  eff_change getE (vanIdeal K ((fun x => x ∘ f) '' {x : κ → ℂ | ∀ p ∈ ps, aeval x p = 0}))
  rw [vanIdeal_eq]
  eff [Descent.descend]

end OAI.NumberTheory.Transcendence.Effective
