module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.Module.PID

/-!
# Conjugation to the transpose

As a finite-dimensional vector space with an operator decomposes into primary cyclic
modules, it admits a symmetric nondegenerate form making the operator self-adjoint.
Thus we get a **symmetric** conjugator between a matrix and its transpose.
-/

noncomputable section

open LinearMap (BilinForm)
open Module Polynomial

namespace OAI.RepresentationTheory.Langlands.GK

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

open Submodule.IsPrincipal

private theorem socle {p : R} (hp : Irreducible p) (n : ℕ)
    (x : R ⧸ Ideal.span {p ^ n}) (hx : x ≠ 0) :
    let a := Ideal.Quotient.mk (Ideal.span {p ^ n}) (p ^ (n - 1))
    a ≠ 0 ∧ x ∣ a := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  let e := Ideal.Quotient.mk (Ideal.span {p ^ n})
  have ker (z) : e z = 0 ↔ p ^ n ∣ z :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let I := Ideal.comap e (Ideal.span {e y})
  have h (z : R) : generator I ∣ z ↔ e y ∣ e z :=
    (mem_iff_generator_dvd I).symm.trans Ideal.mem_span_singleton
  have h₀ : generator I ∣ p ^ n :=
    (h _).mpr (by rw [(ker _).mpr dvd_rfl]; exact dvd_zero _)
  obtain ⟨i, hi, hi'⟩ := (dvd_prime_pow hp.prime n).mp h₀
  have hil : i < n := lt_of_le_of_ne hi (by
    rintro rfl
    exact hx ((ker _).mpr (hi'.symm.dvd.trans ((h _).mpr dvd_rfl))))
  constructor
  · exact (ker _).not.mpr ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).not.mpr (by omega))
  · exact (h _).mp (hi'.dvd.trans (pow_dvd_pow _ (by omega)))

variable (K : Type*) [Field K] [Algebra K R]

private theorem functional {p : R} (hp : Irreducible p) (n : ℕ) :
    ∃ f : (R ⧸ Ideal.span {p ^ n}) →ₗ[K] K, ∀ x, (∀ y, f (x * y) = 0) → x = 0 := by
  let a := Ideal.Quotient.mk (Ideal.span {p ^ n}) (p ^ (n - 1))
  by_cases ha : a = 0
  · exact ⟨0, fun x _ => by_contra fun hx => (socle hp n x hx).1 ha⟩
  obtain ⟨f, hf⟩ := Projective.exists_dual_ne_zero K ha
  refine ⟨f, fun x h => ?_⟩
  by_contra hx
  obtain ⟨y, hy : a = _⟩ := (socle hp n x hx).2
  exact hf (hy ▸ h y)

private theorem form {M : Type*} [AddCommGroup M] [Module K M] [Module R M]
    [IsScalarTower K R M] [Module.Finite R M] (h : IsTorsion R M) :
    ∃ B : BilinForm K M, B.IsSymm ∧ (∀ x, (∀ y, B x y = 0) → x = 0) ∧
      ∀ (r : R) x y, B (r • x) y = B x (r • y) := by
  classical
  obtain ⟨ι, _, p, hp, n, ⟨L⟩⟩ := equiv_directSum_of_isTorsion h
  let E : M ≃ₗ[R] ∀ i, R ⧸ Ideal.span {p i ^ n i} :=
    L.trans (DirectSum.linearEquivFunOnFintype _ _ _)
  choose f hf using fun i => functional K (hp i) (n i)
  have esm (a : K) (x : M) : E (a • x) = a • E x :=
    (E.restrictScalars K).map_smul _ _
  let B : BilinForm K M := LinearMap.mk₂ K (fun x y => ∑ i, f i (E x i * E y i))
    (by intros; simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by intros; simp only [esm, Pi.smul_apply, smul_mul_assoc, map_smul, Finset.smul_sum])
    (by intros; simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by intros; simp only [esm, Pi.smul_apply, mul_smul_comm, map_smul, Finset.smul_sum])
  have eqn (x y : M) : B x y = ∑ i, f i (E x i * E y i) := rfl
  refine ⟨B, ⟨fun x y => by simp only [eqn, mul_comm]⟩, ?_, ?_⟩
  · intro x hx
    apply E.injective
    rw [map_zero]
    funext i
    refine hf i _ fun y => ?_
    specialize hx (E.symm (Pi.single i y))
    rw [eqn, E.apply_symm_apply, Finset.sum_eq_single i, Pi.single_eq_same] at hx
    · exact hx
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, mul_zero, map_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro r x y
    simp only [eqn, map_smul, Pi.smul_apply, smul_mul_assoc, mul_smul_comm]

variable {K}

private theorem form_end {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (T : End K M) : ∃ B : BilinForm K M, B.IsSymm ∧ B.Nondegenerate ∧
      B.compLeft T = B.compRight T := by
  obtain ⟨B, hs, hn, h⟩ := form K (AEval.isTorsion_of_finiteDimensional K M T)
  refine ⟨B, hs, .ofSeparatingLeft hn, ?_⟩
  ext x y
  specialize h X (AEval.of K M T x) (AEval.of K M T y)
  rw [AEval.X_smul_of, AEval.X_smul_of] at h
  exact h

open scoped Matrix

public theorem exists_symmetric_conjugator {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) :
    ∃ B : Matrix n n K, Bᵀ = B ∧ B.det ≠ 0 ∧ Aᵀ * B = B * A := by
  obtain ⟨B, hs, hn, h⟩ := form_end A.toLin'
  refine ⟨B.toMatrix', BilinForm.isSymm_toMatrix'_iff_isSymm.mpr hs, ?_, ?_⟩
  · rwa [← Matrix.nondegenerate_iff_det_ne_zero, BilinForm.nondegenerate_toMatrix'_iff]
  · simpa only [BilinForm.toMatrix'_compLeft, BilinForm.toMatrix'_compRight,
      LinearMap.toMatrix'_toLin'] using congrArg BilinForm.toMatrix' h

end OAI.RepresentationTheory.Langlands.GK
