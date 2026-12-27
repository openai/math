module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Generating the unit ideal in a local ring
-/

namespace OAI.RingTheory.LocalRing

public section

open IsLocalRing

variable {R : Type*} [CommSemiring R] [IsLocalRing R]

theorem span_eq_top_iff {s : Set R} : Ideal.span s = ⊤ ↔ ∃ x ∈ s, IsUnit x := by
  constructor
  · intro h
    have hn : ¬ s ⊆ maximalIdeal R := by
      intro e
      exact (maximalIdeal.isMaximal R).ne_top (top_unique <| h ▸ Ideal.span_le.mpr e)
    obtain ⟨x, hx, hu⟩ := Set.not_subset.mp hn
    exact ⟨x, hx, notMem_maximalIdeal.mp hu⟩
  · rintro ⟨x, hx, hu⟩
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span hx) hu

theorem span_range_eq_top_iff {ι : Type*} {x : ι → R} :
    Ideal.span (Set.range x) = ⊤ ↔ ∃ i, IsUnit (x i) := by
  rw [span_eq_top_iff, Set.exists_range_iff]

end

end OAI.RingTheory.LocalRing
