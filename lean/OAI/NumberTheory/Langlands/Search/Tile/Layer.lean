module

public import OAI.NumberTheory.Langlands.Search.Average
import Mathlib.Tactic.Linarith

/-!
Two elementary estimates on finite sums.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

variable {ι : Type} {s : Finset ι}

/-- The sum of widths of nonoverlapping real intervals. -/
lemma sum_width (l u : ι → ℝ) {a b : ℝ} (h : a ≤ b)
    (hl : ∀ i ∈ s, a ≤ l i) (hu : ∀ i ∈ s, u i ≤ b)
    (hd : (s : Set ι).Pairwise fun i j => u i ≤ l j ∨ u j ≤ l i) :
    ∑ i ∈ s, (u i - l i) ≤ b - a := by
  classical
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases pos : ∀ i ∈ s, l i < u i
    swap
    · push Not at pos
      obtain ⟨i,hi,he⟩ := pos
      rw [← Finset.sum_erase_add _ _ hi]
      refine (add_le_of_nonpos_right (sub_nonpos.mpr he)).trans ?_
      exact ih _ (Finset.erase_ssubset hi) h
          (fun _ hj => hl _ (Finset.mem_of_mem_erase hj))
          (fun _ hj => hu _ (Finset.mem_of_mem_erase hj)) (hd.mono (Finset.erase_subset ..))
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simpa using h
    obtain ⟨i,hi,hm⟩ := s.exists_max_image l hne
    have lt := pos i hi
    rw [← Finset.sum_erase_add _ _ hi]
    refine (add_le_add (ih _ (Finset.erase_ssubset hi) (hl i hi)
      (fun _ hj => hl _ (Finset.mem_of_mem_erase hj)) ?_
      (hd.mono (Finset.erase_subset ..))) le_rfl).trans ?_

    · intro j hj
      obtain ⟨he,hj⟩ := Finset.mem_erase.mp hj
      exact (hd hj hi he).resolve_right ((hm j hj).trans_lt lt).not_ge
    · linarith only [hu i hi]

variable [Fintype ι]

/-- Weighted comparison from threshold comparisons. -/
lemma layer {f w : ι → ℝ} {e b : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ b)
    (h : ∀ t : ℝ, 0 < t → (𝔼 i, mask (t ≤ w i) * f i) ≤ e) :
    (𝔼 i, w i * f i) ≤ b * e := by
  generalize hs : Finset.univ.filter (fun i => 0 < w i) = s
  induction s using Finset.strongInductionOn generalizing w b with
  | _ s ih =>
    have mem (i) : i ∈ s ↔ 0 < w i := by simp [← hs]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have wz (i) : w i = 0 := le_antisymm (not_lt.mp (by simp [← mem])) (hw i)
      simpa [wz] using mul_nonneg hb he
    obtain ⟨k,hk,m⟩ := s.exists_min_image w hne
    let a := w k
    have ha : 0 < a := (mem k).mp hk
    have hab : 0 ≤ b - a := sub_nonneg.mpr (hu k)
    let r (i) := max 0 (w i - a)
    have e' (t : ℝ) (ht : 0 < t) i : (t ≤ r i) = (t + a ≤ w i) := by
      simp only [r, le_max_iff, ht.not_ge, false_or, le_sub_iff_add_le]

    have ss : Finset.univ.filter (fun i => 0 < r i) ⊂ s := by
      constructor
      · intro i hi
        simp [r] at hi
        exact (mem i).mpr (ha.trans hi)
      · intro h'
        simpa [r,a] using h' hk
    have rr : (𝔼 i, r i * f i) ≤ (b - a) * e := by
      refine ih _ ss hab (fun _ => le_max_left ..)
        (fun i => max_le hab (sub_le_sub (hu i) le_rfl)) ?_ rfl
      intro t ht
      simp only [e' t ht]
      exact h _ (add_pos ht ha)
    have eq (i) : w i * f i = a * (mask (a ≤ w i) * f i) + r i * f i := by
      rcases (hw i).eq_or_lt with hw | hw
      · simp [r, ← hw, ha.not_ge, ha.le]
      · have hw : a ≤ w i := m i ((mem i).mpr hw)
        simp [hw, r, sub_mul]
    simp_rw [eq, Finset.expect_add_distrib, ← Finset.mul_expect]
    exact (add_le_add (mul_le_mul_of_nonneg_left (h a ha) ha.le) rr).trans_eq
      (by rw [← add_mul, add_sub_cancel])

end OAI.NumberTheory.Langlands.Search.Tile
