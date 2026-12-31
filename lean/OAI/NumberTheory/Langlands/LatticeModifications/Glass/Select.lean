module

public import OAI.Combinatorics.Langlands.GapSup
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Selecting an array
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open Combinatorics.Langlands



set_option autoImplicit false

variable {L : Type*} [Lattice L] [OrderBot L] [Ranked L]
  {A T : Type*}

private lemma trim (v : A → L) (y : L) {ε : ℝ}
    (hp : 0 < ε) (close : ∀ x, gap (v x) y ≤ ε / 2) :
    ∃ s : Finset A, s.card * (ε/2) ≤ gap y ⊥ ∧
      ∀ x, gap (v x) (s.sup v) ≤ ε := by
  classical
  let M : Set ℝ := {n | ∃ s : Finset A, n = s.card ∧ s.card * ε ≤ gap (s.sup v) ⊥}
  have ne : M.Nonempty := ⟨0, ∅, by simp⟩
  have cap : gap y ⊥ / (ε/2) ∈ upperBounds M := by
    rintro _ ⟨s, rfl, hs⟩
    apply (le_div_iff₀ (half_pos hp)).2
    have h : gap (s.sup v) y ≤ s.card * (ε/2) := by
      simpa using (gap_sup_left ..).trans (Finset.sum_le_sum
        (s := s) (g := fun _ => ε/2) (fun i _ => close i))
    linarith [gap_triangle (s.sup v) y ⊥]
  obtain ⟨_, ⟨s, rfl, h⟩, hi⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ one_pos)
  refine ⟨s, (le_div_iff₀ (half_pos hp)).1 (cap ⟨s, rfl, h⟩), fun x => ?_⟩
  by_cases hx : x ∈ s
  · exact (gap_nonpos.mpr (Finset.le_sup (f := v) hx)).trans hp.le
  by_contra! e
  have : ↑(insert x s).card ∈ M := by
    refine ⟨_, rfl, ?_⟩
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      Finset.sup_insert, gap_chain, sup_bot_eq]
    exact add_le_add e.le h
  have him := le_csSup ⟨_, cap⟩ this
  rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one] at him
  linarith

lemma select_family [Fintype T] (v : T → A → L) (y : T → L) {ε B : ℝ}
    (hp : 0 < ε) (close : ∀ t x, gap (v t x) (y t) ≤ ε / 2)
    (cap : ∀ t, gap (y t) ⊥ ≤ B) :
    ∃ s : Finset A, s.card * (ε/2) ≤ Fintype.card T * B ∧
      ∀ t x, gap (v t x) (s.sup (v t)) ≤ ε := by
  classical
  choose s hs hv using fun t => trim (v t) (y t) hp (close t)
  refine ⟨Finset.univ.biUnion s, ?_, fun t x => ?_⟩
  · refine (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr Finset.card_biUnion_le) (half_pos hp).le).trans ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun t _ => (hs t).trans (cap t))
  · exact (gap_anti_right (Finset.sup_mono (Finset.subset_biUnion_of_mem s
      (Finset.mem_univ t))) _).trans (hv t x)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
