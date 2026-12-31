module

public import OAI.NumberTheory.Langlands.PlacesDefs
public import Mathlib.Algebra.BigOperators.Finprod

/-! Splitting a product into finite and infinite places. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.Place

@[to_additive]
lemma finprod_split {K : Type} [Field K] [NumberField K]
    {M : Type*} [CommMonoid M] (f : Place K → M) (hf : f.HasFiniteMulSupport) :
    ∏ᶠ v, f v = (∏ v : InfinitePlace K, f v) * ∏ᶠ v : FinPlace K, f v := by
  have he : Set.range infinite ∪ Set.range finite = (Set.univ : Set (Place K)) := by
    ext (v|v)
    · exact iff_of_true (.inr ⟨v, rfl⟩) trivial
    · exact iff_of_true (.inl ⟨v, rfl⟩) trivial
  have hd : Disjoint (Set.range (infinite (K := K))) (Set.range finite) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    cases h
  have hi : Function.Injective (infinite (K := K)) := fun _ _ => infinite.inj
  have hj : Function.Injective (finite (K := K)) := fun _ _ => finite.inj
  rw [← finprod_mem_univ, ← he, finprod_mem_union' hd
    (Set.Finite.inter_of_right hf _) (Set.Finite.inter_of_right hf _),
    finprod_mem_range hi, finprod_mem_range hj, finprod_eq_prod_of_fintype]

end OAI.NumberTheory.Langlands.Place
