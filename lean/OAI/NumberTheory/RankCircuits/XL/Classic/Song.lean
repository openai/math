module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Growth
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Euler product and convergence. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open LSeries
namespace Atlas
variable (A : Atlas) {s : ℂ}

def tune (n : ℕ) : ℂ := A.coeff n
@[simp] theorem tune_zero : A.tune 0 = 0 := by simp [tune]

theorem tune_summable (hs : 3/2 < s.re) : Summable (term A.tune s) := by
  have hz : LSeriesSummable (fun _ => 1) ((s.re - 1/2 : ℝ) : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (by simp)
      (by rw [Complex.ofReal_re]; linarith)
  have h := hz.convolution hz
  rw [convolution_def, LSeriesSummable] at h
  refine h.norm.of_norm_bounded fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hp : 0 < (n:ℝ) := by positivity
  rw [norm_term_eq, norm_term_eq, ite_eq_right hn, ite_eq_right hn, tune, Complex.norm_intCast,
    Complex.ofReal_re, Real.rpow_sub hp, ← Real.sqrt_eq_rpow, div_div_eq_mul_div,
    ← Nat.map_div_right_divisors]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa using A.coeff_bound n

theorem tune_product (hs : 3/2 < s.re) :
    HasProd (fun q : Nat.Primes => ∑' k : ℕ, term A.tune s (q.val ^ k)) (LSeries A.tune s) := by
  refine EulerProduct.eulerProduct_hasProd ?_ ?_ (A.tune_summable hs).norm (term_zero ..)
  · simp [tune]
  intro m n h
  simp only [term_def₀ A.tune_zero, tune, A.coeff_mul h, Int.cast_mul, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  rw [mul_mul_mul_comm]

private theorem sum_rec {f : ℕ → ℂ} {t d : ℂ} (hf : Summable f)
    (h0 : f 0 = 1) (h1 : f 1 = t)
    (hr : ∀ k, f (k+2) = t * f (k+1) - d * f k) :
    (1 - t + d)⁻¹ = ∑' k, f k := by
  have hu := hf.tsum_eq_zero_add
  have hs := (summable_nat_add_iff 1).2 hf
  have hv : ∑' k, f (k+1) = f 1 + ∑' k, f (k+2) := hs.tsum_eq_zero_add
  rw [h0] at hu
  rw [h1, tsum_congr hr, (hs.mul_left t).tsum_sub (hf.mul_left d),
    hs.tsum_mul_left, hf.tsum_mul_left] at hv
  apply inv_eq_of_mul_eq_one_right
  linear_combination (1 - t) * hu + hv

theorem factor (hs : 3/2 < s.re) (q : Nat.Primes) :
    ((A.poly q).eval₂ (Int.castRingHom ℂ) ((q : ℂ)^(-s)))⁻¹ =
      ∑' k : ℕ, term A.tune s (q.val ^ k) := by
  have hi : Function.Injective (fun k : ℕ => q.val ^ k) :=
    (pow_right_strictMono₀ q.2.one_lt).injective
  simp only [poly, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Int.coe_castRingHom]
  refine sum_rec ((A.tune_summable hs).comp_injective hi) ?_ ?_ ?_
  · simp [tune]
  · rw [pow_one, term_def₀ A.tune_zero, tune, coeff_prime]
  · intro k
    simp only [term_def₀ A.tune_zero, tune, coeff_pp]
    rw [pp]
    have h j : ((q.val ^ (j+1) : ℕ) : ℂ) ^ (-s) =
        ((q.val ^ j : ℕ) : ℂ) ^ (-s) * (q : ℂ)^(-s) := by
      rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, h (k+1), h k]
    ring

theorem euler (hs : 3/2 < s.re) :
    HasProd (fun q : Nat.Primes =>
      ((A.poly q).eval₂ (Int.castRingHom ℂ) ((q : ℂ)^(-s)))⁻¹) (LSeries A.tune s) := by
  simp_rw [A.factor hs]
  exact A.tune_product hs

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
