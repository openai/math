module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max

/-!
# Monochromatic rectangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass



open Filter
open scoped Classical
set_option autoImplicit false

variable {ι X : Type*} [Fintype ι] [Finite X]

private lemma sameOn (n : ι → ℕ) (s : Finset ι) (f : (ι → ℕ) → X) :
    ∃ z, ∃ q : ι → Finset ℕ, (∀ i ∈ s, (q i).card = n i) ∧ (∀ i ∉ s, q i = {0}) ∧
      ∀ a, (∀ i, a i ∈ q i) → f a = z := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
      refine ⟨f 0, fun _ => {0}, by simp, by simp, fun a ha => congrArg f ?_⟩
      exact funext fun i => Finset.mem_singleton.mp (ha i)
  | @insert i s hi ih =>
      let U : Ultrafilter ℕ := Ultrafilter.of atTop
      have first (a) : ∃ z, ∀ᶠ m in U, f (Function.update a i m) = z := by
        by_contra! h
        obtain ⟨m, hm⟩ := (eventually_all.mpr h).exists
        exact hm _ rfl
      choose g hg using first
      obtain ⟨z, q, card, outside, color⟩ := ih g
      let D : Set ℕ := {m | ∀ a, (∀ i, a i ∈ q i) → f (Function.update a i m) = z}
      have large : ∀ᶠ m in U, m ∈ D := by
        filter_upwards [(eventually_all_finset (Fintype.piFinset q)).mpr fun a _ => hg a] with m hm
        exact fun a ha => (hm a (Fintype.mem_piFinset.mpr ha)).trans (color a ha)
      have infinite : D.Infinite := by
        intro fin
        obtain ⟨M, hM⟩ := fin.bddAbove
        obtain ⟨m, hm, lt⟩ :=
          (large.and ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _))).exists
        exact lt.not_ge (hM hm)
      obtain ⟨t, sub, ct⟩ := infinite.exists_subset_card_eq (n i)
      refine ⟨z, Function.update q i t, ?_, ?_, ?_⟩
      · intro j hj
        obtain rfl | hj := Finset.mem_insert.mp hj
        · simpa
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
          exact card j hj
      · intro j hj
        simp only [Finset.mem_insert, not_or] at hj
        rw [Function.update_of_ne hj.1]
        exact outside j hj.2
      · intro a ha
        have e : a i ∈ D := sub (by simpa using ha i : a i ∈ t)
        simpa using e (Function.update a i 0) (by
          intro j
          by_cases h : j = i
          · subst j; rw [outside i hi]; simp
          · simpa [Function.update_of_ne h] using ha j)

lemma paletteBox (n : ι → ℕ) (f : (ι → ℕ) → X) :
    ∃ z, ∃ q : ι → Finset ℕ, (∀ i, (q i).card = n i) ∧
      ∀ a, (∀ i, a i ∈ q i) → f a = z := by
  obtain ⟨_, _, c, -, h⟩ := sameOn n Finset.univ f
  exact ⟨_, _, fun i => c i (Finset.mem_univ _), h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
