module

public import OAI.RingTheory.TruncatedJet
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear coefficients of truncated jets

The linear coefficient map satisfies the Leibniz rule with the constant
coefficient map. For a polynomial evaluated in exponential coordinates,
its linear coefficients are the corresponding partial derivatives multiplied
by the coordinate and scale. The tangent corank bound is stable under
truncation.
-/

@[expose] public noncomputable section

namespace OAI.RingTheory.Jet

section TangentCorank

variable {ι J : Type*} {i : ℕ}

/-- The coefficients of the linear part of a jet. -/
def linearCoeffs {R : Type*} [CommRing R] : Jet ι i R →ₗ[R] (ι → R) :=
  LinearMap.pi fun c => coeff (Finsupp.single c 1)

theorem linearCoeffs_apply {R : Type*} [CommRing R] (z : Jet ι i R) (c : ι) :
    linearCoeffs z c = coeff (Finsupp.single c 1) z := rfl

variable [Fintype ι] {F : Type*} [Field F]

/-- Augmentation elements with tangent corank at most `g`. -/
structure HasTangentCorankBound (g : ℕ) (G : J → Jet ι i F) : Prop where
  vanish (j) : constant (G j) = 0
  dim : 0 < i →
    Fintype.card ι ≤ (Matrix.of fun j => linearCoeffs (G j)).rank + g

theorem HasTangentCorankBound.trunc {g} {G : J → Jet ι i F} (h : HasTangentCorankBound g G)
    {i'} (hi : i' ≤ i) :
    HasTangentCorankBound g (fun j => Jet.trunc hi (G j)) where
  vanish j := by simp [h.vanish]
  dim hi' := by
    have hlin j : linearCoeffs (Jet.trunc hi (G j)) = linearCoeffs (G j) := by
      funext c
      rw [linearCoeffs_apply, linearCoeffs_apply, coeff_trunc hi (by rw [Finsupp.degree_single]; exact hi')]
    simp_rw [hlin]
    exact h.dim (hi'.trans_le hi)

end TangentCorank

section Derivatives

open MvPolynomial

variable {ι R : Type*} [CommRing R] {r : ℕ}

theorem linearCoeffs_order_zero (z : Jet ι 0 R) : linearCoeffs z = 0 := by
  funext c
  simp only [linearCoeffs_apply, Pi.zero_apply]
  rw [coeff_eq_zero (by simp)]

theorem linearCoeffs_mk (h : 1 ≤ r) (p : MvPolynomial ι R) (c : ι) :
    linearCoeffs (mk r p) c = constantCoeff (pderiv c p) := by
  rw [linearCoeffs_apply, coeff_mk (by simpa using h)]
  simpa using! (MvPolynomial.coeff_pderiv (i := c) p 0).symm

@[simp] theorem linearCoeffs_algebraMap (a : R) : linearCoeffs (algebraMap R (Jet ι r R) a) = 0 := by
  cases r with
  | zero => exact linearCoeffs_order_zero _
  | succ _ =>
    funext c
    rw [← mk_C, linearCoeffs_mk (by simp)]
    simp

@[simp] theorem linearCoeffs_one : linearCoeffs (1 : Jet ι r R) = 0 := by
  rw [← map_one (algebraMap R _), linearCoeffs_algebraMap]

theorem linearCoeffs_mul (x y : Jet ι r R) (c : ι) :
    linearCoeffs (x * y) c = linearCoeffs x c * constant y + constant x * linearCoeffs y c := by
  cases r with
  | zero => simp [linearCoeffs_order_zero]
  | succ r =>
    obtain ⟨p,rfl⟩ := mk_surjective _ x
    obtain ⟨q,rfl⟩ := mk_surjective _ y
    have h : 1 ≤ r + 1 := by simp
    rw [← map_mul, linearCoeffs_mk h, linearCoeffs_mk h, linearCoeffs_mk h, constant_mk, constant_mk,
      pderiv_mul, map_add, map_mul, map_mul]

theorem linearCoeffs_X (h : 1 ≤ r) [DecidableEq ι] (i c : ι) :
    linearCoeffs (X r i : Jet ι r R) c = if i = c then 1 else 0 := by
  rw [← mk_X, linearCoeffs_mk h, pderiv_X]
  rw [Pi.single_apply]
  split <;> simp

variable [Algebra ℚ R] (τ : R) (x : ι → R)

theorem expCoordinate_order_one (i : ι) :
    expCoordinate 1 τ x i = x i • (1 + τ • X 1 i) := by
  rw [expCoordinate, exp_eq_sum (by simp)]
  simp [Finset.sum_range_succ]

theorem linearCoeffs_expCoordinate (h : 1 ≤ r) [DecidableEq ι] (i c : ι) :
    linearCoeffs (expCoordinate r τ x i) c = if i = c then x i * τ else 0 := by
  have e : linearCoeffs (expCoordinate r τ x i) c = linearCoeffs (expCoordinate 1 τ x i) c := by
    rw [linearCoeffs_apply, linearCoeffs_apply, ← coeff_trunc h (by simp), trunc_expCoordinate]
  rw [e, expCoordinate_order_one]
  simp [linearCoeffs_X le_rfl, mul_ite]

variable {A : Type*} [CommRing A] [Algebra A R]

theorem constant_aeval_expCoordinate (r : ℕ) (p : MvPolynomial ι A) :
    constant (aeval (expCoordinate r τ x) p) = aeval x p := by
  change ((constant.restrictScalars A).comp (aeval (expCoordinate r τ x))) p = _
  rw [MvPolynomial.comp_aeval]
  congr 2
  exact funext fun i => constant_expCoordinate ..

theorem linearCoeffs_aeval_expCoordinate (h : 1 ≤ r) (p : MvPolynomial ι A) (c : ι) :
    linearCoeffs (aeval (expCoordinate r τ x) p) c = aeval x (pderiv c p) * (x c * τ) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero, zero_mul]
    rw [IsScalarTower.algebraMap_apply A R (Jet ι r R), linearCoeffs_algebraMap]
    rfl
  | add _ _ hp hq => simp [hp, hq, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, linearCoeffs_mul, hp, constant_expCoordinate, constant_aeval_expCoordinate,
      linearCoeffs_expCoordinate τ x h, pderiv_mul, pderiv_X, Pi.single_apply]
    split
    · subst i
      simp only [map_add, map_mul, aeval_X, map_one]
      ring
    · simp only [mul_zero, add_zero, map_mul, aeval_X]
      ring

end Derivatives

end OAI.RingTheory.Jet
