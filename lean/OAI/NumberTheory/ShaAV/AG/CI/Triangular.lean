module

public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Triangular test independence
-/

public section

namespace SAV.CI

lemma triangular {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (step : ι → ℕ) (test : ι → V →ₗ[K] K) (w : ι → V)
    (diag : ∀ i, test i (w i) = 1)
    (off : ∀ i j, step i ≤ step j → i ≠ j → test i (w j) = 0) :
    LinearIndependent K w := by
  classical
  refine linearIndependent_iff'.mpr fun s c he => ?_
  suffices ∀ n i, step i = n → i ∈ s → c i = 0 from fun i => this (step i) i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi hs
    have h := congrArg (test i) he
    rw [map_zero, map_sum, Finset.sum_eq_single_of_mem i hs] at h
    · rwa [map_smul, diag, smul_eq_mul, mul_one] at h
    · intro j hj hne
      rcases lt_or_ge (step j) (step i) with hlt | hle
      · rw [ih (step j) (hi ▸ hlt) j rfl hj, zero_smul, map_zero]
      · rw [map_smul, off i j hle hne.symm, smul_zero]

open MvPowerSeries

variable {σ K : Type*} [Field K]

@[expose] def Initial (p : MvPowerSeries σ K) (a : σ →₀ ℕ) (r : K) : Prop :=
  (a.degree : ℕ∞) ≤ p.order ∧ homogeneousComponent a.degree p = monomial a r

namespace Initial

variable {p q : MvPowerSeries σ K} {a : σ →₀ ℕ} {r : K}

lemma of_constant (h : constantCoeff p = r) : Initial p 0 r := by
  classical
  refine ⟨by simp, ?_⟩
  ext b
  by_cases hb : b = 0 <;>
    simp [coeff_homogeneousComponent, coeff_C, Finsupp.degree_eq_zero_iff, hb, h]

variable [DecidableEq σ]

lemma coeff_eq (h : Initial p a r) (b : σ →₀ ℕ) (hb : b.degree ≤ a.degree) :
    coeff b p = if b = a then r else 0 := by
  rcases eq_or_lt_of_le hb with hb | hb
  · rw [← coeff_monomial, ← h.2, coeff_homogeneousComponent, if_pos hb]
  · rw [if_neg (show b ≠ a from by rintro rfl; exact lt_irrefl _ hb)]
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hb) h.1)

lemma mul_linear (h : Initial p a r) (hq : constantCoeff q = 0)
    (i : σ) (hi : r ≠ 0 → ∀ j, coeff (Finsupp.single j 1) q = if j = i then 1 else 0) :
    Initial (p * q) (a + Finsupp.single i 1) r := by
  have k : ((1 : ℕ) : ℕ∞) ≤ q.order := by
    simpa using one_le_order_iff_constCoeff_eq_zero.mpr hq
  rw [Initial, map_add, Finsupp.degree_single, Nat.cast_add]
  refine ⟨(add_le_add h.1 k).trans le_order_mul, ?_⟩
  rw [homogeneousComponent_mul_of_le_order h.1 k, h.2]
  by_cases hr : r = 0
  · simp [hr]
  have he : homogeneousComponent 1 q = monomial (Finsupp.single i 1) 1 := by
    ext b
    rw [coeff_homogeneousComponent, coeff_monomial]
    split
    · rename_i hb
      obtain ⟨j,rfl⟩ : b ∈ Set.range (fun j => Finsupp.single j 1) := by
        rw [Finsupp.range_single_one]
        exact hb
      simp only [hi hr, (Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]
    · rename_i hb
      rw [if_neg (show b ≠ Finsupp.single i 1 from by
        rintro rfl; exact hb (Finsupp.degree_single ..))]
  rw [he, monomial_mul_monomial, mul_one]

end Initial
end SAV.CI
