module

public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Selecting an integral subfamily

For the rank argument over a valued field (see Paper 7). A finite
family of vectors has an independent subfamily generating its valuation-ring span.
Just take a minimal generating subfamily. A nonzero linear relation, normalized by
a coefficient of maximal multiplicative valuation, would allow dropping a generator.

This elementary lemma can serve in lieu of the direct-summand argument in the
proof of two:p:rank (lines 659–663). Indeed integral generation is the same
mechanism: after permuting columns to put the selected generators first, a block
unitriangular change could clear all remaining columns.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Crystal

open Module Submodule

set_option autoImplicit false

variable {E D I : Type*} [Field E] [AddCommGroup D] [Module E D]
    (O : ValuationSubring E) (x : I → D)

private theorem independent_of_irredundant [Fintype I]
    (h : ∀ i, x i ∉ span O (x '' {j | j ≠ i})) :
    LinearIndependent E x := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  obtain ⟨i, hi, hi'⟩ := Finset.univ.exists_max_image (fun j ↦ O.valuation (c j))
    ⟨k, Finset.mem_univ k⟩
  have hdiv (j : I) : ∃ a : O, (a : E) * c i = c j :=
    (O.valuation_le_iff ..).mp (hi' j (Finset.mem_univ _))
  by_cases hz : c i = 0
  · obtain ⟨a, ha⟩ := hdiv k
    rw [← ha, hz, mul_zero]
  exfalso
  apply h i
  have hr : (∑ j, ((c i)⁻¹ * c j) • x j) = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, hc, smul_zero]
  rw [← Finset.sum_erase_add _ _ hi, inv_mul_cancel₀ hz, one_smul] at hr
  rw [eq_neg_of_add_eq_zero_right hr]
  apply neg_mem (sum_mem _)
  intro j hj
  obtain ⟨a, ha⟩ := hdiv j
  rw [← ha, mul_comm _ (c i), inv_mul_cancel_left₀ hz]
  exact (span O (x '' {j | j ≠ i})).smul_mem a
    (subset_span ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩)

private theorem independent_selection [Finite I] :
    ∃ S : Set I, LinearIndependent E (fun i : S ↦ x i) ∧ ∀ i, x i ∈ span O (x '' S) := by
  obtain ⟨S, hs, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun S : Set I ↦ ∀ i, x i ∈ span O (x '' S))
    ⟨Set.univ, fun i ↦ subset_span ⟨i, Set.mem_univ _, rfl⟩⟩
  let _ := Fintype.ofFinite S
  refine ⟨S, independent_of_irredundant O (fun i : S ↦ x i) ?_, hs⟩
  intro i hi
  let T : Set I := {j | j ∈ S ∧ j ≠ i}
  have hle : span O (x '' S) ≤ span O (x '' T) := by
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    by_cases he : j = i
    · subst j
      apply span_mono _ hi
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, ⟨k.property, fun h ↦ hk (Subtype.ext h)⟩, rfl⟩
    exact subset_span ⟨j, ⟨hj, he⟩, rfl⟩
  have hsub : S ⊆ T := hmin (fun j ↦ hle (hs j)) (fun _ h ↦ h.1)
  exact (hsub i.property).2 rfl

/-- Reindex the independent generators of the valuation-ring span by the rank
over the field, and return integral coordinates. -/
theorem select_generators [Finite I] :
    let r := finrank E (span E (Set.range x))
    ∃ g : Fin r → I, LinearIndependent E (x ∘ g) ∧
      ∀ i, ∃ c : Fin r → O, x i = ∑ j, (c j : E) • x (g j) := by
  intro r
  obtain ⟨S, hind, hgen⟩ := independent_selection O x
  have hseq : span E (Set.range x) = span E (x '' S) := by
    refine le_antisymm (span_le.mpr ?_) (span_mono (Set.image_subset_range _ _))
    rintro _ ⟨i, rfl⟩
    exact span_le_restrictScalars O E _ (hgen i)
  let _ := Fintype.ofFinite S
  have hcard : Fintype.card S = r := by
    unfold r
    rw [hseq, Set.image_eq_range, finrank_span_eq_card hind]
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j ↦ (e j).val, hind.comp e e.injective, fun i ↦ ?_⟩
  have hi : x i ∈ span O (Set.range (fun j ↦ x (e j))) := by
    apply span_mono _ (hgen i)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨e.symm ⟨k, hk⟩, congrArg (fun t : S ↦ x t) (e.apply_symm_apply _)⟩
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun O).mp hi
  exact ⟨c, hc.symm⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Crystal
