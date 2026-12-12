module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.HilbertWindows
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Scaling the variables of an integer polynomial

Also scaling in reverse, clearing denominators
by a power (the total degree).
Compare Mathlib's univariate `scaleRoots`, and
`MvPowerSeries.rescale`.

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights

open MvPolynomial Real

section

variable {σ R : Type} [CommRing R]

def puff (t : R) (f : ℕ → ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  .ofCoeff (.onFinset P.support (fun m => P.coeff m * t ^ f m.degree)
    fun _ h => mem_support_iff.mpr (left_ne_zero_of_mul h))

abbrev down (t : R) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  puff t (P.totalDegree - ·) P

theorem coeff_puff (t : R) (f : ℕ → ℕ) (P : MvPolynomial σ R) (m) :
    (puff t f P).coeff m = P.coeff m * t ^ f m.degree := rfl

theorem puff_deriv (P : MvPolynomial σ R) (t : R) (i : σ) :
    pderiv i (puff t id P) = C t * puff t id (pderiv i P) := by
  ext m
  rw [coeff_C_mul, coeff_puff, coeff_pderiv, coeff_puff, coeff_pderiv,
    map_add Finsupp.degree, Finsupp.degree_single, id_eq, id_eq, pow_succ]
  ring

theorem puff_down (P : MvPolynomial σ R) (t : R) :
    puff t id (down t P) = C (t ^ P.totalDegree) * P := by
  ext m
  rw [coeff_puff, down, coeff_puff, coeff_C_mul, id_eq, mul_assoc, ← pow_add]
  by_cases h : P.coeff m = 0
  · simp [h]
  have hm : m.degree ≤ P.totalDegree := le_totalDegree (mem_support_iff.mpr h)
  rw [Nat.sub_add_cancel hm, mul_comm]

variable [IsDomain R] {t : R}

lemma puff_support (ht : t ≠ 0) (P : MvPolynomial σ R) (f) :
    (puff t f P).support = P.support := by
  ext m
  simp [mem_support_iff, coeff_puff, ht]

lemma puff_ne (ht : t ≠ 0) {P : MvPolynomial σ R} (hne : P ≠ 0) (f) :
    puff t f P ≠ 0 := by rw [← support_nonempty, puff_support ht, support_nonempty]; exact hne

lemma puff_degree (ht : t ≠ 0) (P : MvPolynomial σ R) (f) :
    (puff t f P).totalDegree = P.totalDegree := by
  simp only [totalDegree, puff_support ht]

variable [Fintype σ] {S : Type} [CommRing S] [Algebra R S]

lemma aeval_puff (ht : t ≠ 0) (P : MvPolynomial σ R) (x : σ → S) :
    aeval x (puff t id P) = aeval (fun i => algebraMap R S t * x i) P := by
  simp only [aeval_def, eval₂_eq', puff_support ht, coeff_puff, id_eq,
    Finsupp.degree_eq_sum, map_mul, map_pow, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, mul_assoc]

lemma aeval_down (ht : t ≠ 0) (P : MvPolynomial σ R) (x : σ → S) :
    aeval (fun i => algebraMap R S t * x i) (down t P) =
      algebraMap R S t ^ P.totalDegree * aeval x P := by
  rw [← aeval_puff ht, puff_down, map_mul, aeval_C, map_pow]

lemma deriv_down (ht : t ≠ 0) (P : MvPolynomial σ R) (i : σ) (x : σ → S) :
    algebraMap R S t * aeval (fun i => algebraMap R S t * x i) (pderiv i (down t P)) =
      algebraMap R S t ^ P.totalDegree * aeval x (pderiv i P) := by
  rw [← aeval_puff ht, ← aeval_C x t, ← map_mul, ← puff_deriv,
    puff_down, pderiv_C_mul, map_mul, aeval_C, map_pow, aeval_C]

end

lemma puff_coeff {σ : Type} {P : MvPolynomial σ ℤ} {B : ℝ}
    (h : CoeffBound B P) (t : ℤ) (f : ℕ → ℕ)
    (hf : ∀ d ≤ P.totalDegree, f d ≤ P.totalDegree) :
    CoeffBound (B + P.totalDegree * ‖t‖) (puff t f P) := by
  intro m
  rw [coeff_puff]
  by_cases hz : P.coeff m = 0
  · simp [hz, (exp_pos _).le]
  rw [norm_mul, norm_pow, exp_add]
  apply mul_le_mul (h m) _ (by positivity) (exp_pos _).le
  have hd : f m.degree ≤ P.totalDegree := hf _ (le_totalDegree (mem_support_iff.mpr hz))
  have ht : ‖t‖ ≤ exp ‖t‖ :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht _).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (norm_nonneg _)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights
