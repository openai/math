module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Changing scale on polynomials
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Price.Expansion

open Polynomial Metric

def pull (a b : ℂ) (p : ℂ[X]) : ℂ[X] := p.comp (C a + C b * X)

lemma eval (a b : ℂ) (p : ℂ[X]) (z : ℂ) :
    (pull a b p).eval z = p.eval (a+b*z) := by simp [pull]


lemma deg (a b : ℂ) (p : ℂ[X]) :
    (pull a b p).natDegree ≤ p.natDegree :=
  natDegree_comp_le.trans (mul_le_of_le_one_right (Nat.zero_le _) (by compute_degree!))

lemma comp (a b c d : ℂ) (p : ℂ[X]) :
    pull c d (pull a b p) = pull (a+b*c) (b*d) p := by
  apply Polynomial.funext
  intro z
  rw [eval,eval,eval]; ring_nf

lemma coeff_scale (b : ℂ) (p : ℂ[X]) (k : ℕ) :
    (pull 0 b p).coeff k = p.coeff k * b^k := by
  simp only [pull,map_zero,zero_add]
  induction p using Polynomial.induction_on' with
  | add _ _ i j => rw [add_comp, coeff_add, coeff_add, i, j, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp_all

private lemma cauchy_id (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z => p.eval z) 0 = k.factorial * p.coeff k := by
  induction k generalizing p with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ', _root_.funext (fun z => p.deriv (x := z)), ih,
      coeff_derivative, Nat.factorial_succ]
    push_cast; ring

variable {p : ℂ[X]} {z : ℂ} {D : ℕ} {R M : ℝ}

lemma unit_coeff (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ M) (k : ℕ) :
    ‖p.coeff k‖ ≤ M := by
  have u := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) k
    zero_lt_one p.differentiable.diffContOnCl (fun z hz => h z (le_of_eq (by simpa using hz)))
  rw [cauchy_id,norm_mul,Complex.norm_natCast,one_pow,div_one] at u
  exact le_of_mul_le_mul_left u (by positivity)

def cost (D : ℕ) (R : ℝ) : ℝ := (D+1)*(max R 1)^D

lemma cost_ge (D : ℕ) (R : ℝ) : 1 ≤ cost D R :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (le_max_right ..))

lemma cost_pos (D : ℕ) (R : ℝ) : 0 < cost D R := lt_of_lt_of_le zero_lt_one (cost_ge D R)

lemma bound_eval (d : p.natDegree ≤ D) (c : ∀ k, ‖p.coeff k‖ ≤ M) (s : ‖z‖ ≤ R) :
    ‖p.eval z‖ ≤ cost D R * M := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le d)]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (D+1), M * (max R 1)^D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,norm_pow]
      exact mul_le_mul (c i)
        ((pow_le_pow_left₀ (norm_nonneg _) (le_max_of_le_left s) i).trans
          (pow_le_pow_right₀ (le_max_right ..) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
        (by positivity) ((norm_nonneg _).trans (c i))
    _ = _ := by simp [cost]; ring

lemma dilate (d : p.natDegree ≤ D) {r : ℝ} (rp : 0 < r)
    (h : ∀ w ∈ closedBall z r, ‖p.eval w‖ ≤ M)
    (w : ℂ) (s : dist w z ≤ R * r) :
    ‖p.eval w‖ ≤ cost D R * M := by

  have c := unit_coeff (p := pull z r p) (M := M) (by
    intro a ha
    rw [eval]
    apply h
    rw [mem_closedBall,dist_eq_norm_sub,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg rp.le]
    exact mul_le_of_le_one_right rp.le ha)
  have e : p.eval w = (pull z r p).eval ((w-z)/r) := by
    rw [eval,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr rp.ne'),add_sub_cancel]
  rw [e]
  apply bound_eval ((deg ..).trans d) c
  rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le,div_le_iff₀ rp,← dist_eq_norm_sub]

lemma disk_coeff (d : p.natDegree ≤ D) {r : ℝ} (rp : 0 < r) (uz : ‖z‖ ≤ 1)
    (h : ∀ w ∈ closedBall z r, ‖p.eval w‖ ≤ M) (k : ℕ) :
    ‖p.coeff k‖ ≤ cost D (2/r) * M := by
  refine unit_coeff (fun w hw => dilate d rp h w ?_) k
  rw [div_mul_cancel₀ _ rp.ne',dist_eq_norm_sub]
  exact (norm_sub_le ..).trans (by linarith)

end OAI.NumberTheory.Langlands.Price.Expansion
