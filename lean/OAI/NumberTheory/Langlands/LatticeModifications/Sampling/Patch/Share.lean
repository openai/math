module

import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Patch

/-!
# Sharing a sampling budget

The combinatorial core of the sharing argument for Paper 4, Theorem 13.2.1.
Written for lower bounds on degrees: we don't have to know equality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set Filter
open scoped Topology

namespace Patch

variable (P : Patch)

/-- Sector `k` can be tested with `b` budget. -/
def Cost (r : ℕ) (j B : ℝ) (k : P.I) (b : ℝ) : Prop :=
  ∃ ps : List P.Pole, j ^ r * ps.length ≤ b ∧
    ∃ δ > 0, P.Catches ps B δ k

/-- Sectors share a ball. -/
def Near (i k : P.I) : Prop :=
  ∃ x y, P.close (i,x) (k,y)

variable [Fintype P.I]

/-- Degree weights for the sharing argument. `w i k` is to be the degree in sector
`k` of the pole projection family based on sector `i`, divided by the native projection
degree. -/
structure Sharing where
  w : P.I → P.I → ℝ
  nn (i k) : 0 ≤ w i k
  total (i) : 1 ≤ ∑ k, w i k
  positive (i k) : 0 < w i k ↔ P.Near i k
  share {i k} : 0 < w i k → ∀ x, ∃ y, P.close (i,x) (k,y)
  equiv : Equivalence P.close

variable {P}

omit [Fintype P.I] in
lemma Catches.mono {ps qs : List P.Pole} {B δ δ' : ℝ} {i : P.I}
    (h : P.Catches ps B δ i) (hp : ps ⊆ qs) (hδ : δ' ≤ δ) :
    P.Catches qs B δ' i := by
  rintro v hv ⟨x, hx⟩
  obtain ⟨a, ha, ha'⟩ := h v hv ⟨x, hx.trans_le hδ⟩
  exact ⟨a, hp ha, ha'⟩

namespace Sharing

variable (S : P.Sharing)

def classes : Setoid P.I where
  r := P.Near
  iseqv := by
    constructor
    · intro i
      by_contra hi
      have z : ∀ k, S.w i k ≤ 0 := by
        intro k
        by_contra! hk
        obtain ⟨x, -, -⟩ := (S.positive i k).mp hk
        exact hi ⟨x, x, S.equiv.refl _⟩
      exact not_le_of_gt zero_lt_one ((S.total i).trans (Finset.sum_nonpos fun k _ => z k))
    · rintro i k ⟨x, y, h⟩
      exact ⟨y, x, S.equiv.symm h⟩
    · rintro i k l ⟨x, y, h⟩ h'
      obtain ⟨z, hz⟩ := S.share ((S.positive k l).mpr h') y
      exact ⟨x, z, S.equiv.trans h hz⟩

/-- Charging sector budget `b k`, saving by weight at any pole family giving it positive
weight, yields a detecting list for the patch. -/
lemma hasList {r : ℕ} {ε j B : ℝ} {b : P.I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (ht : ∑ k, b k ≤ (1 + ε) * P.capacity)
    (h : ∀ i k, 0 < S.w i k → P.Cost r j B k (b k / S.w i k)) :
    P.HasList r ε j B := by
  classical
  let g := Quotient.mk S.classes
  let bill (q) := ∑ k with g k = q, b k
  have aux (q) : ∃ k, g k = q ∧ P.Cost r j B k (bill q) := by
    obtain ⟨i,rfl⟩ := Quotient.exists_rep q
    have hw : ∑ k with g k = g i, S.w i k = ∑ k, S.w i k :=
      Finset.sum_filter_of_ne fun k _ hk =>
        Eq.symm <| Quotient.sound <| (S.positive _ _).mp <| lt_of_le_of_ne (S.nn i k) (Ne.symm hk)
    have hi : ∑ k with g k = g i, b k ≤ ∑ k with g k = g i, bill (g i) * S.w i k := by
      rw [← Finset.mul_sum, hw]
      exact le_mul_of_one_le_right (Finset.sum_nonneg fun k _ => hb k) (S.total i)
    obtain ⟨k,hk,hk'⟩ := Finset.exists_le_of_sum_le ⟨i, by simp⟩ hi
    have he := (Finset.mem_filter.mp hk).2
    have hp := (S.positive i k).mpr (Quotient.exact he.symm)
    obtain ⟨ps,c,hc⟩ := h i k hp
    exact ⟨k, he, ps, c.trans ((div_le_iff₀ hp).mpr hk'), hc⟩
  let : Fintype (Quotient S.classes) := Fintype.ofFinite _
  choose k he lists hc δ hδ hcatches using aux
  obtain ⟨d,hd,hdle⟩ := exists_uniform_pos hδ
  refine ⟨Finset.univ.toList.flatMap lists, ?_, d, hd, ?_⟩
  · rw [List.length_flatMap, ← List.sum_toFinset _ (Finset.nodup_toList _),
      Finset.toList_toFinset, Nat.cast_sum, Finset.mul_sum]
    refine (Finset.sum_le_sum fun q _ => hc q).trans ?_
    unfold bill
    rwa [Finset.sum_fiberwise]
  rintro ⟨i,x⟩
  have hp := (S.positive i (k (g i))).mpr (Quotient.exact (he (g i)).symm)
  obtain ⟨y,hy⟩ := S.share hp x
  refine ⟨_, hy, (hcatches _).mono ?_ (hdle (g i))⟩
  exact fun _ ha => List.mem_flatMap.mpr ⟨_, by simp, ha⟩

end Sharing

end Patch

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
