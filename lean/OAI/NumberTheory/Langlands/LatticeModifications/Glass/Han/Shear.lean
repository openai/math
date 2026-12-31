module

public import OAI.Combinatorics.Langlands.GapSup
public import Mathlib.Data.Fintype.BigOperators

/-!
# Han thinning for grids

Reduce block counts on every axis, preserving payment per survivor.
On each axis, survivor set payoff is submodular; a thinning which includes
or is included in a payoff maximizer works!

Telescope along denominators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han

open Combinatorics.Langlands

set_option autoImplicit false

open Finset Fintype Function

private def Diminishes {α : Type*} [DecidableEq α] (f : Finset α → ℝ) : Prop :=
  ∀ s t, f (s ∪ t) + f (s ∩ t) ≤ f s + f t

private theorem between {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (sub : Diminishes f) (emp : 0 ≤ f ∅) {s : Finset α} (hs : 0 ≤ f s)
    {m : ℕ} (small : m ≤ #s) :
    ∃ t ⊆ s, #t = m ∧ 0 ≤ f t := by
  obtain ⟨u, hu, high⟩ := exists_max_image s.powerset f ⟨s, by simp⟩
  simp only [mem_powerset] at hu high
  rcases le_total m #u with le | le
  · obtain ⟨t, ht, card⟩ := exists_subset_card_eq le
    refine ⟨t, ht.trans hu, card, ?_⟩
    have a := sub t (u \ t)
    rw [union_sdiff_of_subset ht, inter_sdiff_self] at a
    linarith [high (u \ t) (sdiff_subset.trans hu)]
  · obtain ⟨t, in_t, ht, card⟩ := exists_subsuperset_card_eq hu le small
    refine ⟨t, ht, card, ?_⟩
    have a := sub t (u ∪ (s \ t))
    rw [← union_assoc, union_eq_left.mpr in_t, union_sdiff_of_subset ht,
      inter_union_distrib_left, inter_eq_right.mpr in_t, inter_sdiff_self, union_empty] at a
    linarith [high (u ∪ (s \ t)) (union_subset hu sdiff_subset)]

variable {X : Type*} [DecidableEq X] [Fintype X]

private theorem one {f : Finset (X → ℕ) → ℝ}
    (sub : Diminishes f) (emp : 0 ≤ f ∅) {s : X → Finset ℕ} (hs : 0 ≤ f (piFinset s))
    (i : X) {m : ℕ} (small : m ≤ #(s i)) :
    ∃ t ⊆ s i, #t = m ∧ 0 ≤ f (piFinset (update s i t)) := by
  let g (t : Finset ℕ) := f {x ∈ piFinset s | x i ∈ t}
  have eq {t} (ht : t ⊆ s i) : f (piFinset (update s i t)) = g t :=
    congrArg f (piFinset_update_eq_filter_piFinset_mem _ _ ht)
  have step : Diminishes g := by
    intro a b
    unfold g
    simp_rw [mem_union, mem_inter, filter_or, filter_and]
    apply sub
  have pos : 0 ≤ g (s i) := by rwa [← eq (by rfl), update_eq_self]
  obtain ⟨t, ht, card, good⟩ := between step (by simpa [g]) pos small
  exact ⟨t, ht, card, (eq ht).symm ▸ good⟩

private theorem slim {f : Finset (X → ℕ) → ℝ}
    (sub : Diminishes f) (emp : 0 ≤ f ∅) {s : X → Finset ℕ} (hs : 0 ≤ f (piFinset s))
    {m : ℕ} (small : ∀ i, m ≤ #(s i)) :
    ∃ t ≤ s, (∀ i, #(t i) = m) ∧ 0 ≤ f (piFinset t) := by
  have aux (p : Finset X) :
      ∃ t ≤ s, (∀ i, #(t i) = if i ∈ p then m else #(s i)) ∧ 0 ≤ f (piFinset t) := by
    induction p using Finset.induction with
    | empty => exact ⟨s, le_rfl, by simp, hs⟩
    | @insert i p hi ih =>
      obtain ⟨t, ht, card, good⟩ := ih
      obtain ⟨u, hu, count, h⟩ := one sub emp good i (m := m)
        (by simpa [card i, hi] using small i)
      refine ⟨_, ?_, ?_, h⟩
      · intro j
        by_cases e : j = i
        · subst j; rw [update_self]; exact le_trans hu (ht _)
        rw [update_of_ne e]; exact ht _
      · intro j
        by_cases e : j = i
        · subst j; simp [count]
        simpa [e] using card j
  simpa using aux univ

variable {α : Type*} [Lattice α] [OrderBot α] [Ranked α]

private theorem returns {Y : Type*} [DecidableEq Y] (U : Y → α) (P : α) (q : ℝ) :
    Diminishes fun c => gap (c.sup U) P - q * #c := by
  intro s t
  have a := gap_sup_add_gap_inf (s.sup U) (t.sup U) P P
  rw [← sup_union, sup_idem, inf_idem] at a
  have b : gap ((s ∩ t).sup U) P ≤ gap (s.sup U ⊓ t.sup U) P :=
    gap_mono_left (le_inf (sup_mono inter_subset_left) (sup_mono inter_subset_right)) _
  have c := congrArg (fun n : ℕ => q * n) (card_union_add_card_inter s t)
  simp only [Nat.cast_add, mul_add] at c
  linarith

private lemma size {s : X → Finset ℕ} {m : ℕ} (h : ∀ x, #(s x) = m) :
    (#(piFinset s) : ℝ) = (m : ℝ) ^ Fintype.card X := by
  simp [card_piFinset, h]

/-- Han telescope for successive denominators P i, through a final denominator P n.
Block count per axis is m i at stage i.
U is the purchase per group (block tuple). c is its sticker budget.
Cover says that any such grid generates P i mod P (i + 1).
-/
theorem telescope (n : ℕ) (P : ℕ → α) (U : (X → ℕ) → α) (m : ℕ → ℕ) (c : ℝ)
    (pos : ∀ i ≤ n, 0 < m i) (thin : ∀ i < n, m (i + 1) ≤ m i)
    (cover : ∀ i < n, ∀ s : X → Finset ℕ, (∀ x, #(s x) = m i) →
      P i ≤ (piFinset s).sup U ⊔ P (i + 1))
    (cost : ∀ y, gap (U y) (P n) ≤ c) :
    (∑ i ∈ range n, (rk (P i) - rk (P (i + 1))) / (m i : ℝ) ^ Fintype.card X) ≤ c := by
  let q k := ∑ i ∈ range k, (rk (P i) - rk (P (i + 1))) / (m i : ℝ) ^ Fintype.card X
  have den (i) (h : i ≤ n) : 0 < (m i : ℝ) ^ Fintype.card X :=
    pow_pos (Nat.cast_pos.mpr (pos i h)) _
  have survived (i) (hi : i ≤ n) :
      ∃ s : X → Finset ℕ, (∀ x, #(s x) = m i) ∧
        q i * #(piFinset s) ≤ gap ((piFinset s).sup U) (P i) := by
    induction i with
    | zero =>
      exact ⟨fun _ => range (m 0), fun _ => card_range _, by simpa [q] using gap_nonneg _ _⟩
    | succ i ih =>
      obtain ⟨s, hs, earned⟩ := ih (by omega)
      have next : q (i + 1) * #(piFinset s) ≤ gap ((piFinset s).sup U) (P (i + 1)) := by
        have gain := rk_mono (sup_le le_sup_left (cover i hi s hs) :
          (piFinset s).sup U ⊔ P i ≤ _)
        rw [gap_eq, size hs] at earned ⊢
        rw [show q (i + 1) = q i + _ from sum_range_succ _ _, add_mul,
          div_mul_cancel₀ _ (den i (by omega)).ne']
        linarith
      obtain ⟨t, -, ht, kept⟩ :=
        slim (returns U (P (i + 1)) (q (i + 1))) (by simpa using gap_nonneg _ _)
          (sub_nonneg.mpr next) (fun x => (thin i hi).trans_eq (hs x).symm)
      exact ⟨t, ht, sub_nonneg.mp kept⟩
  obtain ⟨s, hs, earned⟩ := survived n le_rfl
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < #(piFinset s) by rw [size hs]; exact den n le_rfl)
  refine le_trans earned ((gap_sup_left ..).trans ?_)
  exact (sum_le_sum (fun y _ => cost y)).trans_eq (by simp [mul_comm])

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han
