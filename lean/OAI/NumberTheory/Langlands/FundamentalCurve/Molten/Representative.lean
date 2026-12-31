module

public import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Precise representative from Haar invariance
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open MeasureTheory.Langlands

open _root_.MeasureTheory Set Filter
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

/-- Fubini gives strict invariance, then saturation of compact subsets gives
a σ-compact representative. -/
theorem representative (H : Subgroup G) (hH : IsCompact (H : Set G))
    {s : Set G} (hs : MeasurableSet s)
    (inv : ∀ k ∈ H, ∀ᵐ x ∂haarProb G, x ∈ s ↔ x * k ∈ s) :
    ∃ r, IsSigmaCompact r ∧ s =ᵐ[haarProb G] r ∧
      ∀ k ∈ H, ∀ x, x ∈ r ↔ x * k ∈ r := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let E : Set G := {x | ∀ᵐ k : H ∂haarProb H, x * (k : G) ∈ s}
  have ae : s =ᵐ[haarProb G] E := by
    have hf : ∀ᵐ x ∂haarProb G, ∀ᵐ k : H ∂haarProb H, x ∈ s ↔ x * (k : G) ∈ s := by
      rw [Measure.ae_ae_comm]
      · exact Eventually.of_forall fun k => inv k k.property
      · apply MeasurableSet.iff
        · exact hs.preimage measurable_fst
        · exact hs.preimage (measurable_fst.mul (measurable_subtype_coe.comp measurable_snd))
    filter_upwards [hf] with x hx
    apply propext
    constructor
    · intro h
      exact hx.mono fun _ h' => h'.mp h
    · intro h
      obtain ⟨_, eq, mem⟩ := (hx.and h).exists
      exact eq.mpr mem
  have step (x : G) (hx : x ∈ E) (k : G) (hk : k ∈ H) : x * k ∈ E := by
    have a := (measurePreserving_mul_left (haarProb H) ⟨k,hk⟩).quasiMeasurePreserving.ae hx
    simpa only [E, mem_ofPred_eq, Subgroup.coe_mul, ← mul_assoc] using a
  obtain ⟨t, sub, ht, eq⟩ := (hs.nullMeasurableSet.congr ae).exists_measurable_subset_ae_eq
  obtain ⟨ε, -, epos, elim⟩ := exists_seq_strictAnti_tendsto' (by simp : (0 : ENNReal) < 1)
  choose K hKt hKc hKe using fun n =>
    ht.exists_isCompact_sdiff_lt (measure_ne_top (haarProb G) _) (epos n).1.ne'
  let R := ⋃ n, K n * (H : Set G)
  have hR (k : G) (hk : k ∈ H) (x : G) (hx : x ∈ R) : x * k ∈ R := by
    obtain ⟨n, hm⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp hm
    rw [mul_assoc]
    exact mem_iUnion.mpr ⟨n, Set.mul_mem_mul hy (H.mul_mem hz hk)⟩
  have htR : t ≤ᵐ[haarProb G] R := by
    refine ae_le_set.mpr <| nonpos_iff_eq_zero.mp <| ge_of_tendsto' elim fun n =>
      (measure_mono ?_).trans (hKe n).le
    intro x hx
    exact ⟨hx.1, fun hm => hx.2 (mem_iUnion.mpr
      ⟨n, mem_mul.mpr ⟨x, hm, 1, H.one_mem, mul_one _⟩⟩)⟩
  refine ⟨R, isSigmaCompact_iUnion_of_isCompact _ (fun n => (hKc n).mul hH),
    ae.trans ((eq.symm.le.trans htR).antisymm ?_), ?_⟩
  · refine Eventually.of_forall fun x hx => ?_
    obtain ⟨n, hm⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp hm
    exact step y (sub (hKt n hy)) z hz
  · intro k hk x
    exact ⟨hR k hk x, fun h => by simpa using hR k⁻¹ (H.inv_mem hk) (x * k) h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
