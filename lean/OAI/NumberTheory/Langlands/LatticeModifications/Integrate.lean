module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lower
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Integrating a tail estimate

The positive displacement ranks (measured at all thresholds) bound
the total length. Here their **majorant** is a step function given by
a finite charge table. So we sum finitely many inequalities without
needing analytic properties of the ranks. Used in Paper 4 `force:tail`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {A : Type*} [Lattice A] [Ranked A] [Lowers A]
variable {I : Type*} [Fintype I] {d m : I → ℝ} {x y : A}

-- In this form a uniform bound by zero beyond the maximum threshold
-- used alone would not exclude an infinite persistent tail: we need
-- that a finite lowering suffices for zero displacement.
private lemma integrate_aux
    (h : ∀ u, 0 ≤ u → TailLE (lower u x) y (∑ i, if u < d i then m i else 0))
    (bd : ∃ t, lower t x ≤ y)
    {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (hn : (Finset.univ.filter (a < d ·)).card ≤ n) :
    gap (lower a x) y ≤ ∑ i, max (d i - a) 0 * m i := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    let s := Finset.univ.filter (a < d ·)
    by_cases he : s.Nonempty
    swap
    · have he' (i) : ¬ a < d i := fun hi => he ⟨i, by simp [s, hi]⟩
      obtain ⟨t, ht⟩ := bd
      let v := max 0 t
      have hv : lower v (lower a x) ≤ y := (lower_mono _ (lower_le ..)).trans
        ((lower_anti (show t ≤ v from le_max_right ..) _).trans ht)
      apply ((h a ha).gap_le (show 0 ≤ v from le_max_left ..) hv).trans
      have hm (i) : max (d i - a) 0 = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt (he' i)))
      simp [he', hm]
    obtain ⟨j, hj, hj'⟩ := Finset.exists_min_image s d he
    have hj'' := (Finset.mem_filter.mp hj).2
    have j0 := ha.trans hj''.le
    have few : Finset.univ.filter (d j < d ·) ⊂ s := by
      constructor
      · simp only [s, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun _ => lt_trans hj''
      · intro he
        exact lt_irrefl _ (Finset.mem_filter.mp (he hj)).2
    have his := ih _ ((Finset.card_lt_card few).trans_le hn) j0 le_rfl
    have hj0 := sub_pos.mpr hj''
    have hstep := h a ha (d j - a) hj0
    rw [clip, ← lower_add hj0.le ha, sub_add_cancel, sub_le_iff_le_add] at hstep
    apply le_trans (le_trans hstep (add_le_add le_rfl his))
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))
    by_cases hi : a < d i
    · rw [ite_eq_left hi, max_eq_left (sub_nonneg.mpr (hj' i (by simp [s, hi]))),
        max_eq_left (sub_nonneg.mpr hi.le), ← add_mul]
      congr 1; abel
    · rw [ite_eq_right hi, max_eq_right (sub_nonpos.mpr ((le_of_not_gt hi).trans hj''.le)),
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hi)), mul_zero, zero_add]

public lemma integrate_tail
    (h : ∀ u, 0 ≤ u → TailLE (lower u x) y (∑ i, if u < d i then m i else 0))
    (bd : ∃ t, lower t x ≤ y) :
    gap x y ≤ ∑ i, max (d i) 0 * m i := by
  simpa using integrate_aux h bd (le_refl 0) le_rfl
