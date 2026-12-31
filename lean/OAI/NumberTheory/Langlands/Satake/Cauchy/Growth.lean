module

public import OAI.NumberTheory.Langlands.Satake.Cauchy.Difference

/-!
# Exponential growth bound and uniqueness

The alternating recurrence determines values away from the staircase by
an order n recurrence decreasing weight.
-/

public section

open Finset

namespace OAI.NumberTheory.Langlands.Satake.Cauchy

open Extensions

variable {n : ℕ} {A : Multiset ℂ} {f G : Vec n → ℂ} {B D : ℝ}

lemma esymm_le (hb : 0 ≤ B) (h : ∀ z ∈ A, ‖z‖ ≤ B) (r : ℕ) :
    ‖A.esymm r‖ ≤ (1+B)^A.card := by
  induction A using Multiset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ _ =>
      rw [Multiset.esymm_of_card_lt _ (by simp)]
      simp
  | cons z A ih =>
    cases r with
    | zero =>
      rw [Multiset.esymm_zero, norm_one]
      exact one_le_pow₀ (by linarith)
    | succ r =>
      rw [Multiset.esymm_cons_succ, Multiset.card_cons, pow_succ', add_mul, one_mul]
      simp only [Multiset.mem_cons, forall_eq_or_imp] at h
      refine (norm_add_le ..).trans (add_le_add (ih h.2 _) ?_)
      rw [norm_mul]
      exact mul_le_mul h.1 (ih h.2 _) (norm_nonneg _) hb

lemma Kernel.bound (h : Kernel A G) (hc : A.card = n)
    (hb : 0 ≤ B) (hA : ∀ z ∈ A, ‖z‖ ≤ B) (hd : 1 ≤ D) (hbd : n * (1+B)^n ≤ D)
    (x : Vec n) :
    ‖G x‖ ≤ ‖G (stair n)‖ * D ^ (wt x - wt (stair n)) := by
  have hd0 : 0 < D := by linarith
  induction x using (measure (fun x : Vec n => (wt x).toNat)).wf.induction with
  | h x ih =>
    by_cases hz : G x = 0
    · rw [hz, norm_zero]; exact mul_nonneg (norm_nonneg _) (zpow_nonneg hd0.le _)
    have hn : 0 ≤ x := by_contra fun he => hz (h.nn x he)
    have hi : Function.Injective x := by_contra fun he => hz (h.isAlt.vanish x he)
    obtain ⟨σ,hs⟩ := exists_strict hn hi
    by_cases he : x ∘ σ = stair n
    · rw [← he, wt_perm, h.isAlt, norm_mul, norm_sgn]
      simp
    obtain ⟨j,hj⟩ := hs.big he
    let i := σ j
    have hx : (n:ℤ) ≤ x i := hj
    have hwt : 0 < wt x := lt_of_lt_of_le
      (lt_of_lt_of_le (by have := i.isLt; omega) hx)
      (single_le_sum (fun j _ => hn j) (mem_univ i))
    have e := h.diff_zero x i hx
    rw [diff, hc, sum_range_succ', Multiset.esymm_zero, spot_zero, pow_zero,
      sub_zero, one_mul, one_mul, add_eq_zero_iff_neg_eq] at e
    let M := ‖G (stair n)‖ * D ^ (wt x - wt (stair n) - 1)
    have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (zpow_nonneg hd0.le _)
    calc
      _ ≤ ∑ _k ∈ range n, (1+B)^n * M := by
        rw [← e, norm_neg]
        refine norm_sum_le_of_le _ fun k _ => ?_
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        refine mul_le_mul (by simpa only [hc] using esymm_le hb hA (k+1)) ?_
          (norm_nonneg _) (by positivity)
        refine (ih _ ?_).trans (mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right₀ hd ?_) (norm_nonneg _))
        · change (wt (x - spot i (k+1))).toNat < (wt x).toNat
          rw [wt_sub, wt_spot]; omega
        · rw [wt_sub, wt_spot]; omega
      _ ≤ D * M := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hbd hM
      _ = _ := by
        unfold M
        rw [mul_left_comm, zpow_sub_one₀ hd0.ne', ← div_eq_mul_inv, mul_div_cancel₀ _ hd0.ne']

/-- Choice of a sufficiently large growth constant. -/
structure Control (n : ℕ) (A : Multiset ℂ) (D : ℝ) : Prop where
  one_le : 1 ≤ D
  large : ∃ B : ℝ, 0 ≤ B ∧ (∀ z ∈ A, ‖z‖ ≤ B) ∧ n * (1+B)^n ≤ D

lemma Control.pos (h : Control n A D) : 0 < D :=
  lt_of_lt_of_le zero_lt_one h.one_le

lemma Series.alt_bound (h : Series A f) (hc : Control n A D) (x) :
    ‖alt (tr f) x‖ ≤ ‖f 0‖ * D ^ (wt x - wt (stair n)) := by
  obtain ⟨_, hb, hA, hbd⟩ := hc.large
  have e := h.kernel.bound h.card hb hA hc.one_le hbd x
  rwa [h.alt_strict (strict_stair n), tr, sub_self] at e

lemma Series.bound (h : Series A f) (hc : Control n A D) (x) :
    ‖f x‖ ≤ ‖f 0‖ * D ^ wt x := by
  by_cases hx : Part x
  · have e := h.alt_bound hc (x + stair n)
    rwa [h.alt_strict hx.strict, tr, add_sub_cancel_right, wt_add, add_sub_cancel_right] at e
  · rw [h.supp x hx, norm_zero]
    exact mul_nonneg (norm_nonneg _) (zpow_nonneg hc.pos.le _)

end OAI.NumberTheory.Langlands.Satake.Cauchy
