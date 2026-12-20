module

public import OAI.RingTheory.LogValuation.Residue
public import OAI.RingTheory.ValueField.Ultrapower
public import OAI.RingTheory.Dimension.TranscendenceDegree
import OAI.RingTheory.ValueField.Embedding
import OAI.RingTheory.LogValuation.Trivial
import OAI.RingTheory.LogValuation.Abhyankar
import OAI.RingTheory.LogValuation.Extension

/-!
# Centers of valuations in the common value field

In an extension of finite transcendence degree, every valuation ring containing
the base field can be represented by a logarithmic valuation in `ValueField`.
Its finite values can all be chosen infinitesimal. This yields valuations in
the same field with any prescribed center.
-/

public section

open OAI.RingTheory

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

section

open _root_.ValuationSubring

variable {K : Type*} [Field K] (R : ValuationSubring K)
  (k : Type*) [Field k] [Algebra k K]

theorem exists_infinitesimal_of_subring (h : ∀ x, algebraMap k K x ∈ R) (hk : enatTrdeg k K < ⊤) :
    ∃ v : LogValuation K ValueField, v.Trivial k ∧ v.ring = R ∧
      (∀ f b, 0 < b → |v.value f| < algebraMap ℝ ValueField b) := by
  have : (ofSubring R).Trivial k :=
    (ofSubring R).trivial_iff_nonpos.mpr fun x => (ofSubring_le_zero_iff R _).mpr (h x)
  have : Countable (Additive R.ValueGroupˣ) := by
    refine Set.countable_univ_iff.mp
      (((ofSubring R).countable_range_value ((ofSubring R).rationalRank_lt_top hk)).mono fun g _ => ?_)
    obtain ⟨x, hx⟩ := ofSubring_surjective R g
    exact ⟨x, (ofSubring R).value_eq hx⟩
  obtain ⟨e, he, hsmall⟩ := ValueField.exists_infinitesimal_embedding (Additive R.ValueGroupˣ)
  refine ⟨(ofSubring R).map e, inferInstance, ValuationSubring.ext _ _ fun x => ?_, ?_⟩
  · rw [LogValuation.mem_ring, LogValuation.map_apply, ← ofSubring_le_zero_iff R]
    simpa only [WithBot.map_zero, map_zero, WithBot.coe_zero] using
      (he.withBot_map.le_iff_le (a := ofSubring R x) (b := 0))
  · simpa only [LogValuation.map_value] using fun f => hsmall ((ofSubring R).value f)

theorem exists_of_subring (h : ∀ x, algebraMap k K x ∈ R) (hk : enatTrdeg k K < ⊤) :
    ∃ v : LogValuation K ValueField, v.Trivial k ∧ v.ring = R := by
  obtain ⟨v, hv, hR, -⟩ := exists_infinitesimal_of_subring R k h hk
  exact ⟨v, hv, hR⟩

end

section

variable (k A K : Type*) [Field k] [CommRing A] [Field K]
  [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K]

theorem exists_infinitesimal_with_center (P : Ideal A) [P.IsPrime]
    (h : RingHom.ker (algebraMap A K) ≤ P) (hk : enatTrdeg k K < ⊤) :
    ∃ v : LogValuation K ValueField, v.Trivial k ∧
      (∀ x, v (algebraMap A K x) ≤ 0) ∧
      (∀ x, v (algebraMap A K x) < 0 ↔ x ∈ P) ∧
      (∀ f b, 0 < b → |v.value f| < algebraMap ℝ ValueField b) := by
  obtain ⟨S, hmem, hnon⟩ := exists_subring_with_center _ P h
  obtain ⟨v, hv, rfl, hs⟩ := exists_infinitesimal_of_subring S k
    (fun x => by rw [IsScalarTower.algebraMap_apply k A K x]; exact hmem _) hk
  refine ⟨v, hv, hmem, fun x => ?_, hs⟩
  let y : v.ring := ⟨_, hmem x⟩
  rw [← hnon]
  change v y < 0 ↔ (y : K) ∈ v.ring.nonunits
  rw [ValuationSubring.coe_mem_nonunits_iff, v.mem_maximalIdeal_iff]

theorem exists_with_center (P : Ideal A) [P.IsPrime]
    (h : RingHom.ker (algebraMap A K) ≤ P) (hk : enatTrdeg k K < ⊤) :
    ∃ v : LogValuation K ValueField, v.Trivial k ∧
      (∀ x, v (algebraMap A K x) ≤ 0) ∧
      (∀ x, v (algebraMap A K x) < 0 ↔ x ∈ P) := by
  obtain ⟨v, hv, ha, hb, -⟩ := exists_infinitesimal_with_center k A K P h hk
  exact ⟨v, hv, ha, hb⟩

end

open IsLocalRing

theorem exists_dominating {k K : Type*} [Field k] [Field K] [Algebra k K]
    (R : Subalgebra k K) [IsLocalRing R] (ht : enatTrdeg k K < ⊤) :
    ∃ v : LogValuation K ValueField,
      (∀ f ∈ R, v.value f ≤ 0 ∧ (v.value f = 0 → f⁻¹ ∈ R)) ∧
      (∀ f b, 0 < b → |v.value f| < algebraMap ℝ ValueField b) := by
  obtain ⟨v, -, h, h', hs⟩ := exists_infinitesimal_with_center k R K (maximalIdeal R)
    (by
      have hi : Function.Injective (algebraMap R K) := Subtype.val_injective
      rw [RingHom.injective_iff_ker_eq_bot] at hi
      rw [hi]
      exact bot_le) ht
  refine ⟨v, fun f hf => ?_, hs⟩
  by_cases hz : f = 0
  · simp [hz]
  have hv := v.eq_value hz
  have hle : v f ≤ 0 := h ⟨f, hf⟩
  refine ⟨WithBot.coe_le_coe.mp (hv ▸ hle), fun he => ?_⟩
  have hu : IsUnit (⟨f, hf⟩ : R) := by
    rw [← notMem_maximalIdeal, ← h']
    change ¬ v f < 0
    simp [hv, he]
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  have hb' : (b : K) * f = 1 := congrArg Subtype.val hb
  rw [← eq_inv_of_mul_eq_one_left hb']
  exact b.property

end OAI.RingTheory.LogValuation
