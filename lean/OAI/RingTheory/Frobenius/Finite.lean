module

public import OAI.RingTheory.AbsoluteDerivation.Basic
public import OAI.RingTheory.Frobenius.Span
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Finite Frobenius and the local p-spanning criterion

This file contains two observations on a ring extension `A → R` in characteristic
`p` for which all `p`th powers belong to the image.

* Under essential finite type, the map is finite.
  Thus an essentially finite type extension of an F-finite ring is F-finite.
* If finite and formally unramified, the map is surjective.
  We recall the criterion of formal unramifiedness using derivations to the
  residue fields (`formallyUnramified_of_subsingleton_derivation`).

We then apply these to `Rᵖ[xᵢ] → R` for an F-finite `R`. The main local criterion
`isPSpanning_of_injective_evals` says that `x : ι → R` spans (for `R` local) as
soon as derivations out to the residue field are determined by their values on `x`.
-/

public section

open Function

namespace OAI.RingTheory.Frobenius

variable {A R : Type*} [CommRing A] [CommRing R]

theorem finite_of_essFiniteType_of_pow [Algebra A R] [Algebra.EssFiniteType A R]
    {p : ℕ} (hp : 0 < p) (h : ∀ x : R, ∃ a, algebraMap A R a = x ^ p) :
    Module.Finite A R := by
  cases p with
  | zero => cases hp
  | succ n =>
    rw [Algebra.finite_iff_isIntegral_and_finiteType]
    constructor
    · refine ⟨fun x => IsIntegral.of_pow hp ?_⟩
      obtain ⟨a, ha⟩ := h x
      rw [← ha]
      exact isIntegral_algebraMap
    obtain ⟨s, hs⟩ := (Algebra.essFiniteType_iff A R).mp inferInstance
    refine ⟨s, top_unique fun x _ => ?_⟩
    obtain ⟨t, ht, ht', hxt⟩ := hs x
    obtain ⟨v, hv⟩ := ht'.exists_right_inv
    obtain ⟨a, ha⟩ := h v
    have e : x * t * t ^ n * algebraMap A R a = x := by
      rw [ha, mul_assoc x, ← pow_succ', mul_assoc, ← mul_pow, hv, one_pow, mul_one]
    rw [← e]
    exact mul_mem (mul_mem hxt (pow_mem ht _)) (Subalgebra.algebraMap_mem _ _)

theorem hom_finite_of_essFiniteType_of_pow {f : A →+* R} (hf : f.EssFiniteType)
    {p : ℕ} (hp : 0 < p) (h : ∀ x : R, ∃ a, f a = x ^ p) :
    f.Finite :=
  @finite_of_essFiniteType_of_pow A R _ _ f.toAlgebra hf p hp h

theorem finite_frobenius_of_essFiniteType {f : A →+* R} (hf : f.EssFiniteType)
    {p : ℕ} [ExpChar A p] [ExpChar R p] (hA : (frobenius A p).Finite) :
    (frobenius R p).Finite := by
  refine hom_finite_of_essFiniteType_of_pow ?_ (expChar_pos R p) fun x => ⟨x, rfl⟩
  apply RingHom.EssFiniteType.of_comp f
  have e : (frobenius R p).comp f = f.comp (frobenius A p) := by
    ext; simp only [RingHom.comp_apply, frobenius_def, map_pow]
  rw [e]
  exact hA.finiteType.essFiniteType.comp hf

variable (A R) in
theorem finite_frobenius_of_perfect (p : ℕ) [ExpChar A p] [ExpChar R p]
    [PerfectRing A p] [Algebra A R] [Algebra.EssFiniteType A R] :
    (frobenius R p).Finite :=
  finite_frobenius_of_essFiniteType (f := algebraMap A R)
    (RingHom.essFiniteType_algebraMap.mpr inferInstance)
    (RingHom.Finite.of_surjective _ (frobeniusEquiv A p).surjective)

section Unramified

open TensorProduct
open scoped KaehlerDifferential

variable [Algebra A R]

theorem surjective_of_unramified_of_pow
    [Algebra.FormallyUnramified A R] [Module.Finite A R]
    {p : ℕ} [ExpChar R p] (h : ∀ x : R, ∃ a, algebraMap A R a = x ^ p) :
    Surjective (algebraMap A R) := by
  let f : R ⊗[A] R →ₐ[R] R := Algebra.TensorProduct.lmul'' A
  have hj : LeftInverse f (algebraMap R (R ⊗[A] R)) := f.commutes
  have := expChar_of_injective_algebraMap hj.injective p
  -- Frobenius on the tensor product factors through the left copy
  have aux (x : R ⊗[A] R) : ∃ y : R, y ⊗ₜ[A] (1 : R) = x ^ p := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [add_tmul, hu, hv, add_pow_expChar]⟩
    | tmul x y =>
      obtain ⟨a, ha⟩ := h y
      exact ⟨a • x ^ p, by
        rw [Algebra.TensorProduct.tmul_pow, ← ha, smul_tmul, Algebra.smul_def, mul_one]⟩
  -- hence, in particular, every idempotent comes from there
  have hid : IsIdempotentElem (KaehlerDifferential.ideal A R) :=
    (Ideal.cotangent_subsingleton_iff _).mp (inferInstanceAs (Subsingleton Ω[R⁄A]))
  obtain ⟨e, he, hsp⟩ :=
    (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg A R)).mp hid
  change RingHom.ker f = _ at hsp
  obtain ⟨y, hy⟩ := aux e
  rw [he.pow_eq (expChar_pos R p).ne'] at hy
  have hz : y = 0 := by
    have he' : e ∈ RingHom.ker f := hsp.symm ▸ Ideal.mem_span_singleton_self e
    exact (hj y).symm.trans ((congrArg f hy).trans he')
  have hi : Injective f := (RingHom.injective_iff_ker_eq_bot f).mpr (by
    rw [hsp, ← hy, hz, zero_tmul]
    exact Submodule.span_zero_singleton _)
  exact Algebra.isEpi_iff_surjective_algebraMap_of_finite.mp ⟨hi⟩

theorem formallyUnramified_of_subsingleton_derivation
    [Algebra.EssFiniteType A R]
    (h : ∀ (m : Ideal R), m.IsMaximal → Subsingleton (Derivation A R (R ⧸ m))) :
    Algebra.FormallyUnramified A R := by
  constructor
  by_contra! hΩ
  obtain ⟨I, f, hI, hf⟩ := Module.exists_surjective_quotient_of_finite R Ω[R⁄A]
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  let g := (Ideal.Quotient.factorₐ R hIm).toLinearMap.comp f
  have hg : Surjective g := (Ideal.Quotient.factor_surjective hIm).comp hf
  have := h m hm
  have e : g = 0 :=
    (KaehlerDifferential.linearMapEquivDerivation A R).injective (Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ := hg 1
  rw [e, LinearMap.zero_apply] at hx
  exact zero_ne_one hx

end Unramified

variable {ι : Type*} {p : ℕ} [Fact p.Prime] [CharP R p]

theorem subring_eq_top_of_injective_evals
    (hr : (frobenius R p).Finite) (x : ι → R)
    (hx : ∀ (m : Ideal R), m.IsMaximal →
      Injective (AbsoluteDerivation.evals (Ideal.Quotient.mk m) x))
    (T : Subring R) (ht : ∀ i, x i ∈ T) (hp : ∀ r : R, r ^ p ∈ T) : T = ⊤ := by
  have hfin : Module.Finite T R := RingHom.finite_algebraMap.mp
    (RingHom.Finite.of_comp_finite (f := (frobenius R p).codRestrict T hp) hr)
  have hun : Algebra.FormallyUnramified T R := by
    apply formallyUnramified_of_subsingleton_derivation
    intro m hm
    let φ (d : Derivation T R (R ⧸ m)) : AbsoluteDerivation (Ideal.Quotient.mk m) :=
      ⟨d, map_add d, fun a b => by
        rw [d.leibniz, Algebra.smul_def, Algebra.smul_def,
          mul_comm _ (d a)]
        rfl⟩
    refine ⟨fun d d' => ?_⟩
    have e : φ d = φ d' := hx _ hm <| funext fun i =>
      (d.map_algebraMap (⟨x i, ht i⟩ : T)).trans (d'.map_algebraMap ⟨_, ht i⟩).symm
    exact DFunLike.ext _ _ fun r => show φ d r = φ d' r from DFunLike.congr_fun e r
  refine top_unique fun r _ => ?_
  obtain ⟨a, rfl⟩ := surjective_of_unramified_of_pow (A := T)
    (p := p) (fun r => ⟨⟨_, hp r⟩, rfl⟩) r
  exact a.2

omit [Fact p.Prime] [CharP R p] in
theorem injective_evals_quotient_of_local
    {K : Type*} [Field K] (f : R →+* K) [IsLocalHom f]
    (x : ι → R) (hx : Injective (AbsoluteDerivation.evals f x)) (m : Ideal R) (hm : m.IsMaximal) :
    Injective (AbsoluteDerivation.evals (Ideal.Quotient.mk m) x) := by
  let g := Ideal.Quotient.lift m f (fun a ha =>
    by_contradiction fun ne => hm.ne_top <|
      m.eq_top_of_isUnit_mem ha (IsLocalHom.map_nonunit a (isUnit_iff_ne_zero.mpr ne)))
  let := Ideal.Quotient.field m
  intro d d' h
  have e : AbsoluteDerivation.postcomp g _ d = AbsoluteDerivation.postcomp g _ d' :=
    hx (funext fun i => congrArg g (congrFun h i))
  exact AbsoluteDerivation.ext fun r => g.injective (DFunLike.congr_fun e r)

variable [Finite ι]

theorem isPSpanning_of_injective_evals_quotient
    (hr : (frobenius R p).Finite) (x : ι → R)
    (hx : ∀ (m : Ideal R), m.IsMaximal →
      Injective (AbsoluteDerivation.evals (Ideal.Quotient.mk m) x)) :
    IsPSpanning p x :=
  pSpan_eq_top.mp <| subring_eq_top_of_injective_evals hr x hx (pSpan p x)
    (mem_pSpan_self p x) (pow_mem_pSpan p x)

theorem isPSpanning_of_injective_evals
    (hr : (frobenius R p).Finite) {K : Type*} [Field K]
    (f : R →+* K) [IsLocalHom f]
    (x : ι → R) (hx : Injective (AbsoluteDerivation.evals f x)) :
    IsPSpanning p x :=
  isPSpanning_of_injective_evals_quotient hr x (injective_evals_quotient_of_local f x hx)

private theorem finiteType_iff_top (f : A →+* R) :
    f.FiniteType ↔ ∃ s : Finset R, ∀ T : Subring R,
      (∀ a, f a ∈ T) → (s : Set R) ⊆ T → T = ⊤ := by
  let := f.toAlgebra
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, fun T hf ht => ?_⟩
    let B : Subalgebra A R := { T with algebraMap_mem' := hf }
    have h : Algebra.adjoin A (s : Set R) ≤ B := Algebra.adjoin_le ht
    rw [hs] at h
    exact top_unique fun r _ => h Algebra.mem_top
  · rintro ⟨s, hs⟩
    refine ⟨s, top_unique fun r _ => ?_⟩
    let B := Algebra.adjoin A (s : Set R)
    change r ∈ B.toSubring
    rw [hs B.toSubring B.algebraMap_mem Algebra.subset_adjoin]
    trivial

theorem exists_isPSpanning
    {q : ℕ} [NeZero q] [IsFrobeniusExponent R q] (h : (frobeniusPower R q).Finite) :
    ∃ s : Finset R, IsPSpanning q (Subtype.val : s → R) := by
  obtain ⟨s, hs⟩ := (finiteType_iff_top _).mp h.finiteType
  exact ⟨s, pSpan_eq_top.mp <| hs _ (pow_mem_pSpan q _) fun i hi =>
    mem_pSpan_self q (Subtype.val : s → R) ⟨i, hi⟩⟩

theorem IsPSpanning.finite_frobeniusPower
    {q : ℕ} [NeZero q] [IsFrobeniusExponent R q] {x : ι → R}
    (h : IsPSpanning q x) : (frobeniusPower R q).Finite := by
  classical
  refine hom_finite_of_essFiniteType_of_pow (RingHom.FiniteType.essFiniteType ?_)
    (NeZero.pos q) fun r => ⟨r, rfl⟩
  refine (finiteType_iff_top _).mpr
    ⟨(Set.finite_range x).toFinset, fun T hp hs => top_unique ?_⟩
  rw [← pSpan_eq_top.mpr h]
  exact pSpan_le.mpr ⟨hp, fun i => hs (by simp)⟩

theorem IsPSpanning.finite_frobenius
    {x : ι → R} (h : IsPSpanning p x) : (frobenius R p).Finite :=
  h.finite_frobeniusPower

end OAI.RingTheory.Frobenius
