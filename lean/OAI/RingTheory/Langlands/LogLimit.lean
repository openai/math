module

public import OAI.ArithmeticGeometry.Langlands.ExpEstimates
public import OAI.RingTheory.Langlands.LogBasic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A limit characterization of the logarithmic series

Binomial expansion and dominated convergence give the formula
`pLog x = lim (x^(p^k)-1)/p^k` for `‖x-1‖ < 1`. This will simplify
the proofs of identities with the logarithm.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace OAI.RingTheory.Langlands

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]

section Binomial

private def binomCoeff (m n : ℕ) : ℚ_[p] :=
  ((n + 1 : ℕ) : ℚ_[p])⁻¹ * ((m - 1).choose n : ℚ_[p])

private lemma binomCoeff_eq {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (m : ℚ_[p]) * binomCoeff p m n = (m.choose (n + 1) : ℚ_[p]) := by
  rw [binomCoeff, inv_mul_eq_div, ← mul_div_assoc]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).mpr
  exact_mod_cast (by simpa only [Nat.sub_add_cancel hm] using Nat.add_one_mul_choose_eq (m - 1) n :
    m * (m - 1).choose n = m.choose (n + 1) * (n + 1))

private lemma p_pow_pos (k : ℕ) : 0 < p ^ k :=
  pow_pos (Fact.out : p.Prime).pos k

public lemma p_pow_tendsto :
    Tendsto (fun k : ℕ ↦ ((p ^ k : ℕ) : ℚ_[p])) atTop (𝓝 0) := by
  simp only [Nat.cast_pow]
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one

private lemma choose_tendsto (n : ℕ) :
    Tendsto (fun k : ℕ ↦ ((p ^ k - 1).choose n : ℚ_[p])) atTop (𝓝 ((-1) ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ((p_pow_tendsto p).mul (ih.const_mul (((n + 1 : ℕ) : ℚ_[p])⁻¹))).sub ih
    rw [zero_mul, zero_sub] at h
    rw [pow_succ, mul_neg_one]
    refine h.congr (fun k ↦ ?_)
    change (↑(p ^ k) : ℚ_[p]) * binomCoeff p (p ^ k) n - _ = _
    rw [binomCoeff_eq p (p_pow_pos p k), sub_eq_iff_eq_add', ← Nat.cast_add,
      ← Nat.choose_succ_succ,
      show (p ^ k - 1).succ = p ^ k from Nat.sub_add_cancel (p_pow_pos p k)]

private lemma norm_binomCoeff_le (m n : ℕ) :
    ‖binomCoeff p m n‖ ≤ ((n + 1 : ℕ) : ℝ) := by
  rw [binomCoeff, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (norm_padic_inv_natCast_le _ _)
  exact_mod_cast Padic.norm_int_le_one (p := p) ((m - 1).choose n)

end Binomial

private lemma summable_bound {r : ℝ} (h0 : 0 ≤ r) (h : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) := by
  have H : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg h0])
  exact (summable_nat_add_iff 1).mpr H

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
include p

private lemma tsum_binom (x : A) {m : ℕ} (hm : 0 < m) :
    ∑' n, binomCoeff p m n • (x - 1) ^ (n + 1) =
      (m : ℚ_[p])⁻¹ • (x ^ m - 1) := by
  rw [tsum_eq_sum (s := range m)]
  · rw [eq_inv_smul_iff₀ (Nat.cast_ne_zero.mpr hm.ne'), smul_sum]
    have H := (Commute.one_right (x - 1)).add_pow m
    rw [sub_add_cancel, sum_range_succ'] at H
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at H
    rw [H, add_sub_cancel_right]
    apply sum_congr rfl
    intro n _
    rw [smul_smul, binomCoeff_eq p hm, Algebra.smul_def, map_natCast]
    exact (Nat.cast_commute _ _).eq
  · intro n hn
    rw [mem_range, not_lt] at hn
    rw [binomCoeff, Nat.choose_eq_zero_of_lt (show m - 1 < n by omega)]
    simp

private lemma tendsto_binomTerm (x : A) (n : ℕ) :
    Tendsto (fun k ↦ binomCoeff p (p ^ k) n • (x - 1) ^ (n + 1))
      atTop (𝓝 (pLogTerm x n)) := by
  rw [pLogTerm_eq ℚ_[p], ← neg_sub x 1, neg_pow, pow_succ (-1), mul_neg_one, neg_mul,
    smul_neg, neg_neg]
  have h := ((choose_tendsto p n).const_mul (((n + 1 : ℕ) : ℚ_[p])⁻¹)).smul
    (tendsto_const_nhds (x := (x - 1) ^ (n + 1)))
  rw [show (-1 : A) ^ n * (x - 1) ^ (n + 1) =
    (-1 : ℚ_[p]) ^ n • (x - 1) ^ (n + 1) by simp [Algebra.smul_def], smul_smul]
  exact h

variable [CompleteSpace A]

public lemma tendsto_pLog {x : A} (hx : ‖x - 1‖ < 1) :
    Tendsto (fun k ↦ ((p ^ k : ℕ) : ℚ_[p])⁻¹ • (x ^ (p ^ k) - 1))
      atTop (𝓝 (pLog x)) := by
  simp only [← tsum_binom p x (p_pow_pos p _), pLog]
  refine tendsto_tsum_of_dominated_convergence (summable_bound (norm_nonneg _) hx)
    (tendsto_binomTerm p x) (Eventually.of_forall fun k n ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul (norm_binomCoeff_le p _ _) (norm_pow_le' _ (Nat.succ_pos n))
    (norm_nonneg _) (by positivity)

omit [CompleteSpace A] in
public lemma norm_pLogTerm_le (x : A) (n : ℕ) :
    ‖pLogTerm x n‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖x - 1‖ ^ (n + 1) := by
  rw [pLogTerm_eq ℚ_[p], norm_neg, norm_smul, norm_sub_rev x]
  exact mul_le_mul (norm_padic_inv_natCast_le p _) (norm_pow_le' _ (Nat.succ_pos n))
    (norm_nonneg _) (by positivity)

public lemma summable_pLogTerm {x : A} (hx : ‖x - 1‖ < 1) :
    Summable (pLogTerm x) :=
  (summable_bound (norm_nonneg _) hx).of_norm_bounded (norm_pLogTerm_le p x)

public lemma hasSum_pLog {x : A} (hx : ‖x - 1‖ < 1) :
    HasSum (pLogTerm x) (pLog x) :=
  (summable_pLogTerm p hx).hasSum

public lemma continuousAt_pLog {x : A} (hx : ‖x - 1‖ < 1) :
    ContinuousAt pLog x := by
  obtain ⟨r, hr, hr1⟩ := exists_between hx
  refine tendsto_tsum_of_dominated_convergence
    (summable_bound ((norm_nonneg _).trans hr.le) hr1) (fun n ↦ ?_) ?_
  · exact (show Continuous fun y : A ↦ pLogTerm y n by unfold pLogTerm; fun_prop).tendsto _
  · filter_upwards [((continuous_id'.sub continuous_const).norm.tendsto x).eventually
      (gt_mem_nhds hr)] with y hy
    intro n
    exact (norm_pLogTerm_le p y n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hy) _) (by positivity))

public lemma map_pLog {B F : Type*} [Ring B] [TopologicalSpace B] [T2Space B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (hf : Continuous f)
    {x : A} (hx : ‖x - 1‖ < 1) : f (pLog x) = pLog (f x) :=
  map_pLog_of_summable f hf (fun n ↦ isUnit_natCast_of_algebra ℚ_[p] n)
    (summable_pLogTerm p hx)

end OAI.RingTheory.Langlands
