module

public import OAI.NumberTheory.Langlands.LAG.Affine
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Intersecting dense affine images

Tool for the supplement on maximal tori: two dominant finite-type maps to
an irreducible affine variety over an algebraically closed field have
intersecting images. Also a criterion for dominance via sections modulo
powers of a point ideal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Transit

set_option autoImplicit false

open Function Set  LAG LAG

open scoped TensorProduct

variable {k R A B : Type} [Field k] [CommRing R] [CommRing A] [CommRing B]

private theorem modPrime [IsDomain R] [Algebra R A] (ha : Injective (algebraMap R A)) :
    ∃ p : Ideal A, p.IsPrime ∧ Injective (algebraMap R (A ⧸ p)) := by
  obtain ⟨p, hp, -, hd⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal A)
    ((⊥ : Ideal R).primeCompl.map (algebraMap R A)) (by
      apply Set.disjoint_left.mpr
      rintro _ he ⟨x, hx, rfl⟩
      exact hx (Ideal.mem_bot.mpr (ha (by rw [map_zero]; exact he))))
  refine ⟨p, hp, (injective_iff_map_eq_zero _).mpr fun x hx => ?_⟩
  by_contra h
  exact disjoint_left.mp hd (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    ⟨x, (fun hx => h (Ideal.mem_bot.mp hx)), rfl⟩

private theorem nontrivial_tensor [IsDomain R] [Algebra R A] [Algebra R B]
    (ha : Injective (algebraMap R A)) (hb : Injective (algebraMap R B)) :
    Nontrivial (A ⊗[R] B) := by
  obtain ⟨p, hp, ip⟩ := modPrime ha
  obtain ⟨q, hq, iq⟩ := modPrime hb
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R _ _ ip iq
  exact (Algebra.TensorProduct.map (R := R)
    (Ideal.Quotient.mkₐ R p) (Ideal.Quotient.mkₐ R q)).toRingHom.domain_nontrivial

variable [Algebra k A] [Algebra k B] [Algebra k R]

private theorem hasPoint [IsAlgClosed k] [Nontrivial A] [Algebra.FiniteType k A] :
    Nonempty (A →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k m)⟩

theorem intersect [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [IsDomain R] {f : R →ₐ[k] A} {g : R →ₐ[k] B} (hf : Injective f) (hg : Injective g) :
    ∃ (a : A →ₐ[k] k) (b : B →ₐ[k] k), a.comp f = b.comp g := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun x => (f.commutes x).symm
  have : IsScalarTower k R B := .of_algebraMap_eq fun x => (g.commutes x).symm
  let i : A →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
  have : Nontrivial (A ⊗[R] B) := nontrivial_tensor hf hg
  have := Algebra.FiniteType.of_restrictScalars_finiteType k R B
  have : Algebra.FiniteType k (A ⊗[R] B) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨p⟩ := hasPoint (k := k) (A := A ⊗[R] B)
  refine ⟨p.comp (i.restrictScalars k), p.comp (j.restrictScalars k),
    DFunLike.ext _ _ fun x => ?_⟩
  exact congrArg p ((i.commutes x).trans (j.commutes x).symm)

variable {X Y : Type} [Coord k X] [Coord k Y] {s t : Set X}

theorem domain (h : ZIrred k (univ : Set X)) : IsDomain (coord k X) := by
  have := h.prime
  rw [vanIdeal_univ] at this
  exact IsDomain.of_bot_isPrime _

variable (k) in
/-- Contains image of a dominant affine map. -/
def Large (s : Set X) : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : Algebra k D) (_ : Algebra.FiniteType k D)
    (i : coord k X →ₐ[k] D),
    Injective i ∧ ∀ a : D →ₐ[k] k, ∃ x ∈ s, point k x = a.comp i

theorem Large.inter_nonempty [IsAlgClosed k] (hs : Large k s) (ht : Large k t)
    (h : ZIrred k (univ : Set X)) : (s ∩ t).Nonempty := by
  have := domain h
  obtain ⟨_, _, _, _, _, hi, hs⟩ := hs
  obtain ⟨_, _, _, _, _, hj, ht⟩ := ht
  obtain ⟨a, b, eq⟩ := intersect hi hj
  obtain ⟨x, hx, ex⟩ := hs a
  obtain ⟨y, hy, ey⟩ := ht b
  obtain rfl := point_injective k (ex.trans (eq.trans ey.symm))
  exact ⟨_, hx, hy⟩

theorem Large.of_approx [Affine k X] [Affine k Y] (h : ZIrred k (univ : Set X))
    {f : Y → X} (hf : Regular k f)
    (E : Set (coord k Y)) (mem : ∀ y, (∀ e ∈ E, point k y e = 0) → f y ∈ s)
    (x₀ : X)
    (approx : ∀ n : ℕ, ∃ (g : X → Y) (hg : Regular k g), (∀ x, f (g x) = x) ∧
      ∀ e ∈ E, hg.pull e ∈ RingHom.ker (point k x₀) ^ n) :
    Large k s := by
  let π := Ideal.Quotient.mkₐ k (Ideal.span E)
  have := finiteType_coord k Y
  refine ⟨_ ⧸ Ideal.span E, inferInstance, inferInstance, inferInstance,
    π.comp hf.pull, ?_, ?_⟩
  · have := domain h
    have := isNoetherianRing_coord k X
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    have pp := Ideal.Quotient.eq_zero_iff_mem.mp hp
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain _
      (RingHom.ker_ne_top (point k x₀)), Ideal.mem_iInf]
    intro n
    obtain ⟨g, hg, eq, good⟩ := approx n
    have sub : Ideal.span E ≤ Ideal.comap hg.pull (RingHom.ker (point k x₀) ^ n) :=
      Ideal.span_le.mpr fun e he => Ideal.mem_comap.mpr (good e he)
    have : hg.pull (hf.pull p) = p :=
      Subtype.ext (funext fun x => congrArg p.val (eq x))
    rw [← this]
    exact Ideal.mem_comap.mp (sub pp)
  · intro a
    obtain ⟨y, hy⟩ := Affine.point_surjective (a.comp π)
    refine ⟨f y, mem y (fun e he => ?_), ?_⟩
    · have : π e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span he)
      rw [hy, AlgHom.comp_apply, this, map_zero]
    · rw [← hf.point_comp_pull, hy, AlgHom.comp_assoc]

theorem approx_inv (p : R →ₐ[k] k) (n : ℕ) {r : R} (h : p r ≠ 0) :
    ∃ s, 1 - r * s ∈ RingHom.ker p ^ n := by
  let a := algebraMap k R (p r)⁻¹
  have mm : 1 - r * a ∈ RingHom.ker p := by
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, p.commutes, Algebra.algebraMap_self_apply,
      mul_inv_cancel₀ h, sub_self]
  obtain ⟨z, hz⟩ := sub_dvd_pow_sub_pow 1 (1 - r * a) n
  rw [one_pow, sub_sub_cancel, mul_assoc] at hz
  exact ⟨a * z, by rw [← hz, sub_sub_cancel]; exact Ideal.pow_mem_pow mm n⟩

private theorem aeval_injective [IsDomain R] {f g : R →ₐ[k] k} {r : R}
    (h : f r ≠ g r) : Injective (Polynomial.aeval (R := k) r) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  by_contra hn
  have ia : IsAlgebraic k r := ⟨p, hn, hp⟩
  have ne : r - algebraMap k R (g r) ≠ 0 := by
    rw [Ne, sub_eq_zero]
    intro e
    exact h ((congrArg f e).trans (f.commutes _))
  have unit := (ia.isIntegral.sub (isIntegral_algebraMap)).isUnit ne
  exact (unit.map g).ne_zero (by rw [map_sub, g.commutes]; exact sub_self _)

theorem char_surj [Affine k X] [Group X] [IsAlgClosed k] (h : ZIrred k (univ : Set X))
    {χ : X →* k} (reg : Regular k χ) {t : X} (ht : χ t ≠ 1) {a : k} (ha : a ≠ 0) :
    ∃ x, χ x = a := by
  have := finiteType_coord k X
  have := domain h
  let r : coord k X := ⟨_, reg.mem⟩
  let s := algebraMap k (coord k X) a * r
  have hr : point k t r ≠ point k 1 r := fun e => ht (e.trans χ.map_one)
  have hs : point k t s ≠ point k 1 s := fun e => hr (mul_left_cancel₀ ha e)
  obtain ⟨f, g, eq⟩ := intersect (aeval_injective hr) (aeval_injective hs)
  obtain ⟨x, rfl⟩ := Affine.point_surjective f
  obtain ⟨y, rfl⟩ := Affine.point_surjective g
  refine ⟨x / y, ?_⟩
  have e := DFunLike.congr_fun eq Polynomial.X
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X] at e
  rw [χ.map_div, div_eq_iff ((Group.isUnit y).map χ).ne_zero]
  exact e
