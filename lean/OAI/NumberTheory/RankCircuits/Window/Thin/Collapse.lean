module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.RankCircuits.Window.Thin.Spacing
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Finset


variable {ι : Type*}

def off (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ) : ℝ :=
  ∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2

lemma off_add_diag (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ) :
    off s m F + ∑ i ∈ s, m i ^ 2 * F i i =
      ∑ i ∈ s, ∑ j ∈ s, m i * m j * F i j := by
  classical
  rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _),
    sum_diag, add_comm]
  simp only [off, sq]

lemma off_congr {s : Finset ι} {m : ι → ℝ} {F G : ι → ι → ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → F i j = G i j) : off s m F = off s m G := by
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hp
  rw [h _ hi _ hj hne]

namespace Thin

variable (F : ι → ι → ℝ)

private def energy (s : Finset ι) (m : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, m i * m j * F i j

private def row (s : Finset ι) (m : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ s, m j * (F i j + F j i)

private lemma energy_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    {m n : ι → ℝ} (hm : ∀ j ∈ s, n j = m j) :
    energy F (insert i s) n =
      energy F s m + n i * row F s m i + n i ^ 2 * F i i := by
  unfold energy row
  simp_rw [sum_insert hi]
  rw [sum_add_distrib, mul_sum]
  have h₁ :
      (∑ j ∈ s, n i * n j * F i j) + (∑ j ∈ s, n j * n i * F j i) =
      ∑ j ∈ s, n i * (m j * (F i j + F j i)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [hm j hj]; ring
  have h₂ : (∑ j ∈ s, ∑ k ∈ s, n j * n k * F j k) =
      ∑ j ∈ s, ∑ k ∈ s, m j * m k * F j k :=
    sum_congr rfl fun j hj => sum_congr rfl fun k hk => by rw [hm j hj, hm k hk]
  rw [h₂, ← h₁]
  ring

private lemma energy_nonpos_iff (D : ℝ) (hd : ∀ i, F i i = -D) (s : Finset ι) (m : ι → ℝ) :
    energy F s m ≤ 0 ↔ off s m F ≤ D * ∑ i ∈ s, m i ^ 2 := by
  rw [energy, ← off_add_diag]
  simp_rw [hd]
  rw [← sum_mul, mul_neg, ← sub_eq_add_neg, sub_nonpos, mul_comm]

/-- It is enough to bound off-diagonal energy on cliques, if all
incompatible pairs and diagonals pay the same penalty. -/
lemma collapse (R : ι → ι → Prop) (D : ℝ)
    (hd : ∀ i, F i i = -D)
    (hedge : ∀ i j, ¬ R i j → F i j = -D ∧ F j i = -D)
    (h : ∀ (s : Finset ι), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j) →
      ∀ m : ι → ℝ, (∀ i, 0 < m i) → off s m F ≤ D * ∑ i ∈ s, m i ^ 2)
    (s : Finset ι) (m : ι → ℝ) (hm : ∀ i, 0 < m i) :
    off s m F ≤ D * ∑ i ∈ s, m i ^ 2 := by
  classical
  rw [← energy_nonpos_iff F D hd]
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    by_cases hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j
    · exact (energy_nonpos_iff F D hd ..).mpr (h s hc m hm)
    push Not at hc
    obtain ⟨i,hi,j,hj,hne,hbad⟩ := hc
    obtain ⟨h₁,h₂⟩ := hedge i j hbad
    let t := s \ {i,j}
    have ht₁ : i ∉ t := by simp [t]
    have ht₂ : j ∉ t := by simp [t]
    have hs : s = insert i (insert j t) := by
      ext; simp [t]; grind
    have hni : i ∉ insert j t := by simp [hne, ht₁]
    have hnj : j ∉ insert i t := by simp [hne.symm, ht₂]
    have key (k : ι) (hk : k ∉ t) (hks : insert k t ⊂ s) :
        energy F t m + (m i + m j) * row F t m k + (m i + m j)^2 * (-D) ≤ 0 := by
      let n (l : ι) := if k = l then m i + m j else m l
      have hmn (l) (hl : l ∈ t) : n l = m l := ite_eq_right (by rintro rfl; contradiction)
      have hn (l) : 0 < n l := by
        unfold n; split
        · exact add_pos (hm _) (hm _)
        · exact hm _
      have := ih _ hks n hn
      rw [energy_insert F hk hmn, show n k = _ by exact ite_eq_left rfl, hd] at this
      exact this
    have hj' := key j ht₂ (by rw [hs]; exact ssubset_insert hni)
    have hi' := key i ht₁ (by rw [hs, insert_comm i j]; exact ssubset_insert hnj)
    have he : row F (insert j t) m i = m j * (-D + -D) + row F t m i := by
      rw [row, sum_insert ht₂, h₁, h₂]; rfl
    rw [hs, energy_insert F hni (m := m) (fun _ _ => rfl),
      energy_insert F ht₂ (m := m) (fun _ _ => rfl), he, hd, hd]
    rcases le_total (row F t m i) (row F t m j) with hle|hle
    · linarith only [hj', mul_le_mul_of_nonneg_left hle (hm i).le]
    · linarith only [hi', mul_le_mul_of_nonneg_left hle (hm j).le]

end Thin

end OAI.NumberTheory.RankCircuits.Window
