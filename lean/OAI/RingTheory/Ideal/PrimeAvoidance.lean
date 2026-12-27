module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Choosing a single function that is a unit at several places

Suppose an ideal generates the unit ideal at each of a family of local rings.
If the corresponding primes form a finite set, one element generates the unit
ideal at every one of the rings. The test rings may vary with the point.
-/

namespace OAI.RingTheory.Ideal

public section

open _root_.Ideal IsLocalRing

variable {ι R : Type*} [CommRing R] {I : Ideal R}

/-- Prime avoidance for a family with finite range. -/
theorem exists_mem_forall_notMem {P : ι → Ideal R} (hf : (Set.range P).Finite)
    (hp : ∀ i, (P i).IsPrime) (h : ∀ i, ¬ I ≤ P i) :
    ∃ x ∈ I, ∀ i, x ∉ P i := by
  have avoid := subset_union_prime_finite hf (I := I) (f := id) ⊥ ⊥
    (by rintro _ ⟨i, rfl⟩ _ _; exact hp i)
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp (avoid.not.mpr (by
    rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact h i hi))
  exact ⟨x, hx, fun i hi => hn (Set.mem_iUnion₂.mpr ⟨P i, ⟨i, rfl⟩, hi⟩)⟩

variable {S : ι → Type*} [∀ i, CommRing (S i)]
  (f : ∀ i, R →+* S i)

/-- If each map takes some element of the ideal to one, the same element can be
chosen for a finite family. No locality or surjectivity of the maps is needed. -/
theorem exists_mem_forall_eq_one [Finite ι] (h : ∀ i, ∃ x ∈ I, f i x = 1) :
    ∃ x ∈ I, ∀ i, f i x = 1 := by
  let := Fintype.ofFinite ι
  choose x hx hfx using h
  refine ⟨1 - ∏ i, (1 - x i), ?_, fun i => ?_⟩
  · have e (i) : Ideal.Quotient.mk I (x i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hx i)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [map_prod, e]
  · rw [map_sub, map_one, map_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_sub, map_one, hfx, sub_self]), sub_zero]

variable [∀ i, IsLocalRing (S i)]

theorem exists_mem_forall_isUnit_of_finite_range
    (hf : (Set.range fun i => (maximalIdeal _).comap (f i)).Finite)
    (h : ∀ i, ∃ x ∈ I, IsUnit (f i x)) :
    ∃ x ∈ I, ∀ i, IsUnit (f i x) := by
  obtain ⟨x, hx, hn⟩ := exists_mem_forall_notMem hf (fun _ => inferInstance) (I := I)
    (fun i hi => by
      obtain ⟨a, ha, hu⟩ := h i
      exact notMem_maximalIdeal.mpr hu (hi ha))
  exact ⟨x, hx, fun i => notMem_maximalIdeal.mp (hn i)⟩

theorem exists_mem_forall_isUnit [Finite ι] (h : ∀ i, ∃ x ∈ I, IsUnit (f i x)) :
    ∃ x ∈ I, ∀ i, IsUnit (f i x) :=
  exists_mem_forall_isUnit_of_finite_range f (Set.finite_range _) h

end

end OAI.RingTheory.Ideal
