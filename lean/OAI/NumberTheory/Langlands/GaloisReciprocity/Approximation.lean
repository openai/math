module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Approximation lemma for constituent selection

Used to streamline both directions of the ascent/descent in Core.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Filter

variable {M A : Type*} [DecidableEq A]

/-- Count coincidences, with multiplicity on both sides. -/
def overlap (s t : Multiset A) : ℕ :=
  (s.map fun a => t.count a).sum

private theorem overlap_cons (a : A) (s t : Multiset A) :
    overlap (a ::ₘ s) t = t.count a + overlap s t := by
  simp only [overlap, Multiset.map_cons, Multiset.sum_cons]

private theorem overlap_pos {s t : Multiset A} :
    0 < overlap s t ↔ ∃ a ∈ s, a ∈ t := by
  induction s using Multiset.induction with
  | empty => simp [overlap]
  | cons a s ih =>
    simp [overlap_cons, Nat.add_pos_iff_pos_or_pos, Multiset.count_pos,
      ih, or_and_right, exists_or]

private theorem overlap_extract {s t : Multiset A} (h : overlap s t = 1)
    {a b : A} (ha : a ∈ s) (ha' : a ∈ t) (hb : b ∈ s) :
    t.count b = if a = b then 1 else 0 := by
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [overlap_cons] at h
  have := Multiset.count_pos.mpr ha'
  split
  · subst b
    omega
  · rw [Multiset.mem_cons] at hb
    by_contra hne
    have : 0 < overlap s' t :=
      overlap_pos.mpr ⟨b, hb.resolve_left (Ne.symm ‹¬_›),
        Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)⟩
    omega

private theorem overlap_delta (s t : Multiset A) (a : A)
    (h : ∀ b ∈ s, t.count b = if a = b then 1 else 0) :
    overlap s t = s.count a := by
  induction s using Multiset.induction with
  | empty => simp [overlap]
  | cons b s ih =>
    rw [overlap_cons, h b (by simp), ih, Multiset.count_cons, add_comm]
    exact fun _ hb => h _ (Multiset.mem_cons.mpr (.inr hb))

/-- Suppose we can set desired overlap counts `f m` simultaneously
on any finite list of tests `m : M`, by using the multiset
of some test `p` with `f p = 1`. Then the desired counts are exactly
given by a **single** `a` (i.e., by overlapping with the singleton `{a}`),
which occurs in at least one multiset. -/
theorem overlap_approximation (r : M → Multiset A) (f : M → ℕ)
    (h : ∀ s : Finset M, ∃ p : M, f p = 1 ∧ ∀ m ∈ s, overlap (r m) (r p) = f m) :
    ∃ a, (∃ m, a ∈ r m) ∧ ∀ m, (r m).count a = f m := by
  classical
  choose p hp hp' using h
  have he (m) : ∀ᶠ i in atTop, overlap (r m) (r (p i)) = f m :=
    (eventually_ge_atTop ({m} : Finset M)).mono fun i hi =>
      hp' i m (hi (Finset.mem_singleton_self m))
  have h1 (j) : ∀ᶠ i in atTop, overlap (r (p j)) (r (p i)) = 1 := hp j ▸ he (p j)

  -- Ask for overlap one with a fixed multiset; find a recurring element.
  have hf : ∃ᶠ i in atTop, ∃ a ∈ (r (p ∅)).toFinset, a ∈ r (p i) := by
    refine Eventually.frequently ((h1 ∅).mono ?_)
    intro i hi
    simp only [Multiset.mem_toFinset, ← overlap_pos, hi]
    exact Nat.one_pos
  obtain ⟨a, ha, fa⟩ := (frequently_exists_finset _).mp hf

  -- Along recurrences of a, multiplicities stabilize to the desired delta.
  have hd (b) : ∀ᶠ i in atTop,
      a ∈ r (p i) → (r (p i)).count b = if a = b then 1 else 0 := by
    by_cases hocc : ∃ j, a ∈ r (p j) ∧ b ∈ r (p j)
    · obtain ⟨j, haj, hbj⟩ := hocc
      exact (h1 j).mono fun i hji hai => overlap_extract hji haj hai hbj
    · refine Eventually.of_forall fun i hai => ?_
      have hb : b ∉ r (p i) := fun hb => hocc ⟨i, hai, hb⟩
      rw [ite_eq_right (ne_of_mem_of_not_mem hai hb)]
      exact Multiset.count_eq_zero.mpr hb

  refine ⟨a, ⟨_, Multiset.mem_toFinset.mp ha⟩, fun m => ?_⟩
  obtain ⟨i, ⟨ha', hm⟩, hd'⟩ :=
    ((fa.and_eventually (he m)).and_eventually
      ((eventually_all_finset (r m).toFinset).mpr (fun b _ => hd b))).exists
  rw [← hm]
  exact (overlap_delta _ _ _ fun b hb => hd' b (Multiset.mem_toFinset.mpr hb) ha').symm

end OAI.NumberTheory.Langlands.GaloisReciprocity
