module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.BalanceBasic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Leading decomposition and nuisance

Let `V i` be a family in a lattice with rank. Fix any linear order.
For each `i`, call the sum of its predecessors the **prior**. The
**leading contribution** of `Y i ≤ V i` is its rank modulo the
prior. Their sum is a lower bound on the rank of `∑ Y i` by rank
modularity. An upper bound is that sum plus rank of the
**nuisance**, the sum of the intersections of each `V i` with
its prior.

Main theorem: the nuisance is small if `V` is balanced (or similar).
This uses a greedy coloring; compare the random splitting in the
manuscript (lem:Id-split).

Main corollary: `Balanced.exists_clears`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset

variable {L : Type*} [Lattice L]
variable {ι : Type*}

/-- Rank of `x` modulo `y`; like `gap`, also for nonstrict rank functions. -/
def gain (r : L → ℝ) (x y : L) : ℝ := r x - r (x ⊓ y)

variable [BoundedOrder L] {r : L → ℝ}

namespace IsRank

variable (hr : IsRank r)
include hr

lemma gain_eq (x y : L) : gain r x y = r (x ⊔ y) - r y := by
  unfold gain; linarith only [hr.modular x y]

lemma gain_anti (x : L) {y z : L} (h : y ≤ z) : gain r x z ≤ gain r x y :=
  sub_le_sub le_rfl (hr.mono (inf_le_inf le_rfl h))

lemma gain_sup_le (x y z : L) :
    gain r (x ⊔ y) z ≤ gain r x z + gain r y z := by
  calc
    _ = gain r x (y ⊔ z) + gain r y z := by
      rw [hr.gain_eq, sup_assoc, hr.gain_eq, hr.gain_eq]
      exact (sub_add_sub_cancel ..).symm
    _ ≤ _ := add_le_add (hr.gain_anti _ le_sup_right) le_rfl

lemma gain_finset_sup_le (s : Finset ι) (V : ι → L) (z : L) :
    gain r (s.sup V) z ≤ ∑ i ∈ s, gain r (V i) z := by
  classical
  induction s using Finset.induction with
  | empty => simp only [sup_empty, sum_empty, gain, bot_inf_eq, sub_self, le_refl]
  | @insert i s hi ih =>
    rw [sup_insert, sum_insert hi]
    exact (hr.gain_sup_le ..).trans (add_le_add le_rfl ih)

end IsRank

section leading

variable [LinearOrder ι]

def prior (s : Finset ι) (V : ι → L) (i : ι) : L :=
  ({j ∈ s | j < i}).sup V

def nuisance (s : Finset ι) (V : ι → L) : L :=
  s.sup fun i => V i ⊓ prior s V i

variable {s : Finset ι} {i : ι}

private lemma prior_insert (V : ι → L) {j : ι} (h : j ≤ i) :
    prior (insert i s) V j = prior s V j := by
  rw [prior, filter_insert, ite_eq_right (not_lt.mpr h), ← prior]

private lemma prior_last (V : ι → L) (h : ∀ j ∈ s, j < i) :
    prior (insert i s) V i = s.sup V := by
  rw [prior_insert _ le_rfl, prior, filter_true_of_mem h]

private lemma nuisance_insert (V : ι → L) (h : ∀ j ∈ s, j < i) :
    nuisance (insert i s) V = V i ⊓ s.sup V ⊔ nuisance s V := by
  rw [nuisance, sup_insert, prior_last _ h, nuisance]
  refine congrArg (V i ⊓ s.sup V ⊔ ·) (sup_congr rfl fun j hj => ?_)
  rw [prior_insert V (h j hj).le]

namespace IsRank

variable (hr : IsRank r)
include hr

theorem sum_prior (s : Finset ι) (V : ι → L) :
    ∑ i ∈ s, gain r (V i) (prior s V i) = r (s.sup V) := by
  induction s using induction_on_max with
  | empty => rw [sum_empty, sup_empty, hr.bot]
  | insert i s hi ih =>
    have hs : i ∉ s := fun h => lt_irrefl _ (hi i h)
    rw [sum_insert hs, prior_last V hi, sup_insert, hr.gain_eq,
      sub_add, sub_eq_self, sub_eq_zero, ← ih]
    refine sum_congr rfl fun j hj => ?_
    rw [prior_insert V (hi j hj).le]

variable {V Y : ι → L}

theorem sum_prior_le (h : ∀ i ∈ s, Y i ≤ V i) :
    ∑ i ∈ s, gain r (Y i) (prior s V i) ≤ r (s.sup Y) := by
  rw [← hr.sum_prior]
  refine sum_le_sum fun i _ => hr.gain_anti _ ?_
  exact sup_mono_fun fun j hj => h j (mem_filter.mp hj).1

theorem gain_nuisance_le_prior (hi : i ∈ s) {x : L} (h : x ≤ V i) :
    gain r x (nuisance s V) ≤ gain r x (prior s V i) := by
  have hN : V i ⊓ prior s V i ≤ nuisance s V :=
    le_sup (f := fun j => V j ⊓ prior s V j) hi
  exact sub_le_sub le_rfl (hr.mono (le_inf inf_le_left ((inf_le_inf h le_rfl).trans hN)))

theorem le_sum_prior (h : ∀ i ∈ s, Y i ≤ V i) :
    r (s.sup Y) ≤ ∑ i ∈ s, gain r (Y i) (prior s V i) + r (nuisance s V) := by
  calc
    _ ≤ gain r (s.sup Y) (nuisance s V) + r (nuisance s V) := by
      rw [hr.gain_eq, sub_add_cancel]
      exact hr.mono le_sup_left
    _ ≤ _ := add_le_add ((hr.gain_finset_sup_le ..).trans
      (sum_le_sum fun i hi => hr.gain_nuisance_le_prior hi (h i hi))) le_rfl

theorem clears_nuisance [Fintype ι] (V : ι → L) : Clears r (nuisance univ V) V := by
  intro s
  rw [← hr.sum_prior]
  refine sum_le_sum fun i _ =>
    (hr.gain_nuisance_le_prior (mem_univ i) le_rfl).trans (hr.gain_anti _ ?_)
  exact sup_mono (filter_subset_filter _ (subset_univ _))

end IsRank
end leading

namespace IsRank

/-! ## Greedy coloring

Clearly high intersection between two parts means the family is
not very balanced. We show that if nuisance is high, this happens.
Color red/blue in order. At each step, write `a, b` for the red and
blue joint observations so far, and `n` for the nuisance so far.
We maintain

    gain n a + gain n b ≤ rank (a ⊓ b).

We can do so by choosing whichever color will more increase the
intersection. This increase pays for the nuisance increment
on the opposite color.
-/

variable (hr : IsRank r)
include hr

private lemma inter_add (x a b : L) :
    r ((x ⊔ a) ⊓ b) = gain r (x ⊓ (a ⊔ b)) a + r (a ⊓ b) := by
  rw [gain, inf_assoc, inf_eq_right.mpr (show a ≤ a ⊔ b from le_sup_left)]
  have h := hr.modular (x ⊔ a) b
  rw [sup_assoc] at h
  linarith only [h, hr.modular x (a ⊔ b), hr.modular x a, hr.modular a b]

private lemma color_red {x y a b n : L} (hy : y = x ⊓ (a ⊔ b))
    (h : gain r n a + gain r n b ≤ r (a ⊓ b))
    (hcol : gain r y b ≤ gain r y a) :
    gain r (y ⊔ n) (x ⊔ a) + gain r (y ⊔ n) b ≤ r ((x ⊔ a) ⊓ b) := by
  have hleft : gain r (y ⊔ n) (x ⊔ a) ≤ gain r n a := by
    have hle : y ≤ x ⊔ a := hy.le.trans (inf_le_left.trans le_sup_left)
    apply (hr.gain_sup_le ..).trans
    rw [gain, inf_eq_left.mpr hle, sub_self, zero_add]
    exact hr.gain_anti _ le_sup_right
  rw [hr.inter_add, ← hy]
  linarith only [hleft, hr.gain_sup_le y n b, h, hcol]

private lemma rank_of_invariant {a b n : L}
    (h : gain r n a + gain r n b ≤ r (a ⊓ b)) : r n ≤ 2 * r (a ⊓ b) := by
  unfold gain at h
  have hsup : n ⊓ a ⊔ n ⊓ b ≤ n := _root_.sup_le inf_le_left inf_le_left
  have hinf : (n ⊓ a) ⊓ (n ⊓ b) ≤ a ⊓ b := inf_le_inf inf_le_right inf_le_right
  linarith only [h, hr.modular (n ⊓ a) (n ⊓ b), hr.mono hsup, hr.mono hinf]

variable [LinearOrder ι]

private lemma coloring (V : ι → L) (s : Finset ι) :
    ∃ a b : Finset ι, a ∪ b = s ∧ Disjoint a b ∧
      gain r (nuisance s V) (a.sup V) + gain r (nuisance s V) (b.sup V) ≤
        r (a.sup V ⊓ b.sup V) := by
  induction s using induction_on_max with
  | empty =>
    refine ⟨∅, ∅, union_empty _, disjoint_empty_left _, ?_⟩
    simp only [nuisance, sup_empty, gain, inf_idem, sub_self, hr.bot, add_zero, le_refl]
  | insert i s hi ih =>
    let y := V i ⊓ s.sup V
    -- Allow swapping red and blue before adding red.
    obtain ⟨a, b, hu, hd, h, hc⟩ : ∃ a b : Finset ι, a ∪ b = s ∧ Disjoint a b ∧
        gain r (nuisance s V) (a.sup V) + gain r (nuisance s V) (b.sup V) ≤
          r (a.sup V ⊓ b.sup V) ∧
        gain r y (b.sup V) ≤ gain r y (a.sup V) := by
      obtain ⟨a, b, hu, hd, h⟩ := ih
      rcases le_total (gain r y (b.sup V)) (gain r y (a.sup V)) with hc | hc
      · exact ⟨a, b, hu, hd, h, hc⟩
      · refine ⟨b, a, (union_comm ..).trans hu, hd.symm, ?_, hc⟩
        rw [add_comm, inf_comm]
        exact h
    refine ⟨insert i a, b, by rw [insert_union, hu], disjoint_insert_left.mpr ⟨?_, hd⟩, ?_⟩
    · have hb : b ⊆ s := hu ▸ subset_union_right
      exact fun hmem => lt_irrefl _ (hi _ (hb hmem))
    · rw [nuisance_insert V hi, sup_insert]
      exact hr.color_red (by rw [← sup_union, hu]) h hc

theorem nuisance_bound_by_partition (s : Finset ι) (V : ι → L) :
    ∃ a b : Finset ι, a ∪ b = s ∧ Disjoint a b ∧
      r (nuisance s V) ≤ 2 * r (a.sup V ⊓ b.sup V) := by
  obtain ⟨a, b, hu, hd, h⟩ := hr.coloring V s
  exact ⟨a, b, hu, hd, hr.rank_of_invariant h⟩

theorem nuisance_le {s : Finset ι} {V : ι → L} {m : ι → ℝ} {ε : ℝ}
    (hup : ∀ a ⊆ s, r (a.sup V) ≤ ∑ i ∈ a, m i + ε)
    (hlow : ∑ i ∈ s, m i - ε ≤ r (s.sup V)) :
    r (nuisance s V) ≤ 6 * ε := by
  obtain ⟨a, b, rfl, hd, h⟩ := hr.nuisance_bound_by_partition s V
  rw [sum_union hd, sup_union] at hlow
  linarith only [h, hlow, hr.modular (a.sup V) (b.sup V),
    hup a subset_union_left, hup b subset_union_right]

end IsRank

theorem Balanced.exists_clears [Fintype ι] {V : ι → L} {m : ι → ℝ} {ε : ℝ}
    (h : Balanced r V m ε) (hr : IsRank r) :
    ∃ n, r n ≤ 6 * ε ∧ Clears r n V := by
  let := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  refine ⟨_, hr.nuisance_le (m := m) ?_ ?_, hr.clears_nuisance V⟩
  · intro a _
    linarith only [(abs_le.mp (h.error a)).2]
  · linarith only [(abs_le.mp (h.error univ)).1]

section deviation

variable [Fintype ι]

theorem sum_abs_sub_bound {f g : ι → ℝ} {c d : ℝ}
    (h : ∀ s : Finset ι, (∑ i ∈ s, f i) - ∑ i ∈ s, g i ≤ c)
    (h' : ∀ s : Finset ι, (∑ i ∈ s, g i) - ∑ i ∈ s, f i ≤ d) :
    ∑ i, |f i - g i| ≤ c + d := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => g i ≤ f i)]
  apply add_le_add
  · apply le_trans _ (h {i | g i ≤ f i})
    rw [← sum_sub_distrib]
    refine (sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr ?_)).le
    exact (mem_filter.mp hi).2
  · apply le_trans _ (h' {i | ¬g i ≤ f i})
    rw [← sum_sub_distrib]
    refine (sum_congr rfl fun i hi => ?_).le
    rw [abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (le_of_not_ge (mem_filter.mp hi).2)

theorem Clears.deviation {n : L} {V : ι → L} {m : ι → ℝ} {ε : ℝ}
    (hn : Clears r n V) (hr : IsRank r) (h : Balanced r V m ε) :
    ∑ i, |gain r (V i) n - m i| ≤ 2 * ε + r n := by
  rw [two_mul, add_assoc]
  apply sum_abs_sub_bound
  · intro s
    exact (sub_le_sub (hn s) le_rfl).trans (abs_sub_le_iff.mp (h.error s)).1
  · intro s
    have j := hr.gain_finset_sup_le s V n
    rw [hr.gain_eq] at j
    have k : r (s.sup V) ≤ r (s.sup V ⊔ n) := hr.mono le_sup_left
    linarith only [j, k, (abs_sub_le_iff.mp (h.error s)).2]

end deviation

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
