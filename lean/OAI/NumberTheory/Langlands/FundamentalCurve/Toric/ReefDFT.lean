module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Finite Fourier sampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace ReefDFT

open Polynomial Finset
open scoped Real

def gen (n : ℕ) := Complex.exp (2 * π * Complex.I / n)
def phase (n j : ℕ) := gen n ^ j

variable {n : ℕ}

lemma prim (h : 0 < n) : IsPrimitiveRoot (gen n) n :=
  Complex.isPrimitiveRoot_exp _ h.ne'

lemma phase_pow (j : ℕ) : phase n j ^ n = 1 := by
  rcases n.eq_zero_or_pos with rfl|h
  · simp
  rw [phase, pow_right_comm, (prim h).pow_eq_one, one_pow]

@[simp] lemma norm_phase (n j) : ‖phase n j‖ = 1 := by
  simp [phase, gen, Complex.norm_exp]

@[simp] lemma phase_ne (n j) : phase n j ≠ 0 := by simp [phase, gen]

lemma phase_comm (n i j) : phase n i ^ j = phase n j ^ i := pow_right_comm ..

lemma orth {i j : ℕ} (hi : i < n) (hj : j < n) :
    ∑ k ∈ range n, (phase n i / phase n j) ^ k = if i = j then (n:ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  have h' : phase n i / phase n j ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (phase_ne _ _)]
    exact fun e => h ((prim (by omega)).pow_inj hi hj e)
  rw [geom_sum_eq h', div_pow, phase_pow, phase_pow]
  simp

lemma sample (p : ℂ[X]) (h : p.natDegree < n) (z : ℂ) {j} (hj : j < n) :
    ∑ k ∈ range n, p.eval (z * phase n k) / phase n k ^ j =
      p.coeff j * z ^ j * n := by
  conv_lhs =>
    enter [2, k]
    rw [eval_eq_sum_range' h, div_eq_mul_inv, sum_mul]
    enter [2, i]
    rw [← div_eq_mul_inv, mul_pow, ← mul_assoc, mul_div_assoc, phase_comm n k i, phase_comm n k j, ← div_pow]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [orth hj hj, ite_eq_left rfl]
  intro i hi hne
  rw [orth (mem_range.mp hi) hj, ite_eq_right hne, mul_zero]

lemma cauchy (p : ℂ[X]) (j : ℕ) (b c : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = Real.exp (-b) → ‖p.eval z‖ ≤ c) :
    ‖p.coeff j‖ ≤ c * Real.exp (j*b) := by
  let n := p.natDegree + j + 1
  have e := sample (n := n) p (by dsimp [n]; omega)
    (Real.exp (-b)) (j := j) (by dsimp [n]; omega)
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, neg_mul_eq_mul_neg,
    Real.exp_nat_mul]
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by dsimp [n]; positivity)
  replace e := congrArg norm e
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
    Complex.norm_natCast] at e
  rw [← e]
  refine (norm_sum_le_of_le _ (n := fun _ => c) (fun k _ => ?_)).trans (by simp [mul_comm])
  simpa only [norm_div, norm_pow, norm_phase, one_pow, div_one] using
    (h ((Real.exp (-b) : ℝ) * phase n k) (by simp [Complex.norm_exp]))

lemma cauchyAt (p : ℂ[X]) (z : ℂ) (j : ℕ) (b c : ℝ)
    (h : ∀ u : ℂ, ‖u-z‖ = Real.exp (-b) → ‖p.eval u‖ ≤ c) :
    ‖(taylor z p).coeff j‖ ≤ c * Real.exp (j*b) := by
  apply cauchy
  intro u hu
  rw [taylor_eval]
  exact h _ (by simpa)

lemma sub_one (j : ℕ) : ‖phase n j - 1‖ ≤ 16 * j / n := by
  let x : ℂ := j * (2 * π * Complex.I / n)
  have h : phase n j = Complex.exp x := (Complex.exp_nat_mul ..).symm
  have a : ‖x‖ ≤ 8 * j / n := by
    simp [x, abs_of_pos Real.pi_pos]
    rw [← mul_div_assoc, mul_comm (8:ℝ)]
    gcongr
    nlinarith [Real.pi_le_four]
  refine le_trans (b := 2 * ‖x‖) ?_ (by grw [a]; exact le_of_eq (by ring))
  by_cases hx : ‖x‖ ≤ 1
  · rw [h]; exact Complex.norm_exp_sub_one_le hx
  · exact (norm_sub_le ..).trans (by rw [norm_phase, norm_one]; linarith)

lemma arc {m d q j : ℕ} (hm : 0 < m) (hj : j < d) :
    ‖phase (m*d) (q*d+j) - phase m q‖ ≤ 16 / m := by
  have hd : 0 < d := by omega
  have e : phase (m*d) (q*d) = phase m q := by
    unfold phase gen
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  rw [show phase _ (q*d+j) = phase (m*d) (q*d) * phase (m*d) j from pow_add .., e,
    ← mul_sub_one, norm_mul, norm_phase, one_mul]
  refine (sub_one _).trans ?_
  push_cast
  field_simp
  exact_mod_cast hj.le
end ReefDFT
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
