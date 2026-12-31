module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Witness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# The price argument

Comparing a global marginal increment `x` with main local increments `y j` should
give `y j ≈ p j * x`. Here's the mechanism: `x` shouldn't exceed the cost (sum of
increments) of *any* selection of main and spare vertices of share ≥1. Supplementing
the sites in deficit by a suitably cheap selection from spare gives a relation;
this takes the form of our cone condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open Finset

variable {J J' : Type*} [Fintype J] [Fintype J']

/-- Supplementation lemma: accumulate share, paying at most ambient average price. -/
theorem exists_supplement (q z : J → ℝ) {ε t : ℝ} (hq : ∑ j, q j = 1)
    (hz : 0 ≤ ∑ j, z j) (hε : 0 ≤ ε) (hmax : ∀ j, q j ≤ ε)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ s : Finset J, t ≤ s.sum q ∧ s.sum z ≤ (t + ε) * ∑ j, z j := by
  classical
  -- Keep a nonpositive deficit and share at most t+ε.
  let f j := z j - q j * ∑ j, z j
  let A := univ.filter fun s : Finset J => s.sum f ≤ 0 ∧ s.sum q ≤ t + ε
  have hA : A.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by rw [sum_empty], by rw [sum_empty]; exact add_nonneg ht hε⟩⟩
  obtain ⟨s, hs, hcard⟩ := A.exists_max_image Finset.card hA
  obtain ⟨-, hs, hs'⟩ := mem_filter.mp hs
  refine ⟨s, ?_, le_trans ?_ (mul_le_mul_of_nonneg_right hs' hz)⟩
  · by_contra! hn
    have hcomp : sᶜ.Nonempty := by
      rw [nonempty_iff_ne_empty]
      change ¬ sᶜ = ⊥
      rw [compl_eq_bot]
      exact show s ≠ univ from fun e => (ht'.trans (by rw [e, hq])).not_gt hn
    have hpos (j) (hj : j ∈ sᶜ) : -s.sum f < f j := by
      by_contra! h
      rw [mem_compl] at hj
      have hc := hcard (insert j s) (mem_filter.mpr ⟨mem_univ _, by
        rw [sum_insert hj]
        linarith only [h], by
        rw [sum_insert hj, add_comm]
        exact add_le_add hn.le (hmax j)⟩)
      simp only [card_insert_of_notMem hj, Nat.not_add_one_le_self] at hc
    obtain ⟨j, hj⟩ := hcomp
    have : -s.sum f < sᶜ.sum f :=
      (hpos j hj).trans_le (single_le_sum (fun k hk =>
        (neg_nonneg.mpr hs).trans (hpos k hk).le) hj)
    rw [neg_lt_iff_pos_add', sum_add_sum_compl] at this
    simp only [sum_sub_distrib, ← sum_mul, hq, one_mul, sub_self, lt_self_iff_false] at this
  · simpa only [f, sum_sub_distrib, ← sum_mul, sub_nonpos] using hs

theorem cone_of_selection {x : ℝ} {p y : J → ℝ} {q z : J' → ℝ} {ε h : ℝ}
    (hε : 0 ≤ ε) (hh : 0 ≤ h)
    (hp : ∑ j, p j = 1) (hp0 : ∀ j, 0 ≤ p j)
    (hq : ∑ j, q j = 1) (hmax : ∀ j, q j ≤ ε)
    (hz : ∀ j, 0 ≤ z j)
    (hsel : ∀ (s : Finset J) (t : Finset J'), 1 ≤ s.sum p + t.sum q →
      x ≤ s.sum y + t.sum z + h) :
    Cone p x y ((1 + ε) * (∑ j, z j) + 2 * h) := by
  classical
  let s := univ.filter fun j => 0 ≤ p j * x - y j
  have hs : s.sum p ≤ 1 := by
    rw [← hp]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp0 i)
  have hs0 : 0 ≤ s.sum p := sum_nonneg fun i _ => hp0 i
  obtain ⟨t, ht, ht'⟩ := exists_supplement q z hq (sum_nonneg fun i _ => hz i) hε hmax
    (sub_nonneg.mpr hs) (sub_le_self _ hs0)
  have hsel₁ := hsel ∅ univ (by rw [sum_empty, hq, zero_add])
  rw [sum_empty, zero_add] at hsel₁
  have hsel₂ := hsel s t (by linarith only [ht])
  have hdef : ∑ j ∈ s, (p j * x - y j) ≤ (1 + ε) * (∑ j, z j) + 2 * h - x := by
    rw [sum_sub_distrib, ← sum_mul]
    linarith only [ht', hsel₂, mul_le_mul_of_nonneg_left hsel₁ hs0,
      mul_le_mul_of_nonneg_right hs hh]
  intro c hc w hw
  have : (∑ j, p j * w j) * x - ∑ j, w j * y j ≤ c * ((1 + ε) * (∑ j, z j) + 2 * h - x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hdef hc)
    rw [sum_mul, ← sum_sub_distrib, mul_sum, sum_filter]
    apply sum_le_sum
    intro j _
    rw [mul_comm (p j), mul_assoc, ← mul_sub]
    split_ifs with e
    · exact mul_le_mul_of_nonneg_right (hw j).2 e
    · exact mul_nonpos_of_nonneg_of_nonpos (hw j).1 (le_of_not_ge e)
  linarith only [this]

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
