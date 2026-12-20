module

public import OAI.NumberTheory.RankCircuits.EC.World
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Elementary polynomial bound
-/

public section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPolynomial

variable (w : World) {σ : Type*}

lemma v_eval_le_of_support (P : MvPolynomial σ ℂ) {B C D : ℝ}
    (hD : 0 ≤ D) (hd : ∀ d ∈ P.support, B ^ d.degree ≤ D)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x : σ → ℂ} (hx : ∀ i, w.v (x i) ≤ B) :
    w.v (eval x P) ≤ w.loss P.support.card * C * D := by
  have hC := (w.v.nonneg _).trans (hc 0)
  rw [mul_assoc, eval_eq]
  refine w.v_sum _ _ (mul_nonneg hC hD) fun d hd' => ?_
  rw [map_mul]
  refine mul_le_mul (hc d) (le_trans ?_ (hd d hd')) (w.v.nonneg _) hC
  rw [map_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => w.v.nonneg _)
  intro i _
  rw [map_pow]
  exact pow_le_pow_left₀ (w.v.nonneg _) (hx i) _

lemma v_eval_le (P : MvPolynomial σ ℂ) {B C : ℝ}
    (hB : 1 ≤ B)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x : σ → ℂ} (hx : ∀ i, w.v (x i) ≤ B) :
    w.v (eval x P) ≤ w.loss P.support.card * C * B ^ P.totalDegree :=
  w.v_eval_le_of_support P (pow_nonneg (by positivity) _)
    (fun _ hd => pow_le_pow_right₀ hB (le_totalDegree hd)) hc hx

lemma v_eval_le_of_isHomogeneous {P : MvPolynomial σ ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n) {B C : ℝ} (hB : 0 ≤ B)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x : σ → ℂ} (hx : ∀ i, w.v (x i) ≤ B) :
    w.v (eval x P) ≤ w.loss P.support.card * C * B ^ n := by
  refine w.v_eval_le_of_support P (pow_nonneg hB _) ?_ hc hx
  intro d hd
  rw [Finsupp.degree_apply, ← hP.degree_eq_sum_deg_support hd]

end OAI.NumberTheory.RankCircuits.EC.World
