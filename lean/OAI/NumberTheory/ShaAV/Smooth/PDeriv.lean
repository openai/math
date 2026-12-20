module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Euler derivations and partial derivatives of multivariate power series

We define the Euler derivation for any additive weighting of monomials. For the
weight which takes the exponent at variable `i`, dividing the result by that variable
gives the partial derivative.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace MvPowerSeries

variable {σ R : Type*} [CommSemiring R]

section Euler

variable (w : (σ →₀ ℕ) →+ ℕ)

def eulerLinear : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  LinearMap.pi (φ := fun _ => R) fun d => (w d : R) • coeff d

lemma coeff_eulerLinear (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (eulerLinear w f) = w d * coeff d f := rfl

/-- The Euler derivation for monomial weight `w`. -/
def euler : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) where
  toLinearMap := eulerLinear w
  map_one_eq_zero' := by
    classical
    ext d
    rw [coeff_eulerLinear, coeff_one]
    split
    · subst d; simp
    · simp
  leibniz' f g := by
    classical
    rw [smul_eq_mul, smul_eq_mul, mul_comm g]
    ext d
    rw [coeff_eulerLinear, coeff_mul, map_add, coeff_mul, coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.mem_antidiagonal.mp hp, map_add, Nat.cast_add, coeff_eulerLinear,
      coeff_eulerLinear, add_mul]
    ac_rfl

lemma coeff_euler (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (euler w f) = w d * coeff d f := rfl

lemma euler_X (i : σ) :
    euler w (X i : MvPowerSeries σ R) = (w (Finsupp.single i 1) : R) • X i := by
  classical
  ext d
  rw [coeff_euler, coeff_smul, coeff_X]
  split
  · subst d; rfl
  · simp

end Euler

def eulerPDerivLinear (i : σ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  LinearMap.pi (φ := fun _ => R) fun d => ((d i : R) + 1) • coeff (d + Finsupp.single i 1)

lemma coeff_eulerPDerivLinear (i : σ) (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (eulerPDerivLinear i f) = ((d i : R) + 1) * coeff (d + Finsupp.single i 1) f := rfl

lemma X_mul_injective (i : σ) :
    Function.Injective (HMul.hMul (X i : MvPowerSeries σ R) : MvPowerSeries σ R → MvPowerSeries σ R) := by
  intro f g h
  ext d
  replace h := congrArg (coeff (d + Finsupp.single i 1)) h
  simpa [X, coeff_monomial_mul] using h

lemma X_mul_eulerPDerivLinear (i : σ) (f : MvPowerSeries σ R) :
    X i * eulerPDerivLinear i f = euler (Finsupp.applyAddHom i) f := by
  ext d
  rw [X, coeff_monomial_mul, coeff_euler]
  by_cases h : Finsupp.single i 1 ≤ d
  · obtain ⟨e, rfl⟩ := exists_add_of_le h
    rw [add_comm (Finsupp.single i 1)]
    simp [coeff_eulerPDerivLinear]
  · rw [if_neg h]
    rw [Finsupp.single_le_iff] at h
    have hd : d i = 0 := Nat.eq_zero_of_not_pos h
    simp [hd]

/-- Partial differentiation in one variable. -/
def eulerPDeriv (i : σ) : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) where
  toLinearMap := eulerPDerivLinear i
  map_one_eq_zero' := by
    apply X_mul_injective i
    rw [X_mul_eulerPDerivLinear, Derivation.map_one_eq_zero, mul_zero]
  leibniz' f g := by
    apply X_mul_injective i
    rw [smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm (X i) f, mul_left_comm (X i) g,
      X_mul_eulerPDerivLinear, X_mul_eulerPDerivLinear, X_mul_eulerPDerivLinear, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]

lemma coeff_eulerPDeriv (i : σ) (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (eulerPDeriv i f) = ((d i : R) + 1) * coeff (d + Finsupp.single i 1) f := rfl

lemma X_mul_eulerPDeriv (i : σ) (f : MvPowerSeries σ R) :
    X i * eulerPDeriv i f = euler (Finsupp.applyAddHom i) f :=
  X_mul_eulerPDerivLinear i f

lemma constantCoeff_eulerPDeriv (i : σ) (f : MvPowerSeries σ R) :
    constantCoeff (eulerPDeriv i f) = coeff (Finsupp.single i 1) f := by
  simpa using coeff_eulerPDeriv i 0 f

lemma eulerPDeriv_C (i : σ) (r : R) : eulerPDeriv i (C r) = 0 :=
  (eulerPDeriv i).map_algebraMap r

lemma eulerPDeriv_X [DecidableEq σ] (i j : σ) :
    eulerPDeriv i (X j : MvPowerSeries σ R) = if i = j then 1 else 0 := by
  apply X_mul_injective i
  rw [X_mul_eulerPDeriv, euler_X]
  split
  · subst j; simp
  · rename_i h; simp [Ne.symm h]

end MvPowerSeries
