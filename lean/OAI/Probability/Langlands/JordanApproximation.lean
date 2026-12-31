module

public import OAI.NumberTheory.Langlands.JordanSet.Set
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UrysohnsLemma

/-! Jordan-set approximations by regularity. -/

@[expose] public section
noncomputable section

namespace OAI.Probability.Langlands

open NumberTheory.Langlands

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {s t : Set X}

omit [TopologicalSpace X] in
theorem dense_measure_level_zero [SFinite μ] {f : X → ℝ} (hf : Measurable f) :
    Dense {b | μ {x | f x = b} = 0} := by
  apply Measure.dense_of_ae (μ := volume)
  rw [ae_iff]
  apply Set.Countable.measure_zero
  exact (Measure.countable_meas_level_set_pos (μ := μ) hf).mono
    (fun _ h ↦ pos_iff_ne_zero.mpr h)

variable [OpensMeasurableSpace X] [SFinite μ] [T2Space X] [LocallyCompactSpace X]

theorem exists_isOpen_jordanSet (μ : Measure X) [SFinite μ]
    (hs : IsCompact s) (ht : IsOpen t) (hst : s ⊆ t) :
    ∃ u, IsOpen u ∧ JordanSet μ u ∧ s ⊆ u ∧ closure u ⊆ t := by
  obtain ⟨f, h1, h0, hc, _⟩ :=
    exists_continuous_one_zero_of_isCompact hs ht.isClosed_compl
      (disjoint_compl_right.mono_left hst)
  obtain ⟨b, hb, hb0, hb1⟩ := (dense_measure_level_zero (μ := μ)
    f.continuous.measurable).exists_between zero_lt_one
  let u := f ⁻¹' Ioi b
  have hu : IsOpen u := isOpen_Ioi.preimage f.continuous
  have hpos : ∀ x ∈ closure u, 0 < f x := by
    intro x hx
    have h := f.continuous.closure_preimage_subset _ hx
    rw [closure_Ioi] at h
    exact hb0.trans_le h
  refine ⟨u, hu, ⟨hu.measurableSet, ?_, ?_⟩, ?_, ?_⟩
  · exact hc.of_isClosed_subset isClosed_closure (fun x hx ↦ subset_closure (hpos x hx).ne')
  · apply measure_mono_null (f.continuous.frontier_preimage_subset _)
    rw [frontier_Ioi]
    exact hb
  · intro x hx
    exact hb1.trans_eq (h1 hx).symm
  · intro x hx
    by_contra h
    exact (hpos x hx).ne' (h0 h)

theorem exists_isOpen_jordanSet_mem (μ : Measure X) [SFinite μ] {x : X} (hs : s ∈ 𝓝 x) :
    ∃ u, IsOpen u ∧ JordanSet μ u ∧ x ∈ u ∧ closure u ⊆ s := by
  obtain ⟨u, hu, hj, hx, h⟩ := exists_isOpen_jordanSet μ
    isCompact_singleton isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hs))
  exact ⟨u, hu, hj, hx (mem_singleton _), h.trans interior_subset⟩

variable [μ.Regular] {ε : ℝ≥0∞}

theorem exists_isOpen_jordanSet_outer (hs : IsCompact s) (ht : IsOpen t)
    (hst : s ⊆ t) (hε : ε ≠ 0) :
    ∃ u, IsOpen u ∧ JordanSet μ u ∧ s ⊆ u ∧ closure u ⊆ t ∧ μ (closure u \ s) < ε := by
  obtain ⟨v, hv, hv', _, hvε⟩ := hs.measurableSet.exists_isOpen_sdiff_lt
    (hs.measure_lt_top (μ := μ)).ne hε
  obtain ⟨u, hu, hj, hs, h⟩ := exists_isOpen_jordanSet μ hs (hv'.inter ht) (subset_inter hv hst)
  exact ⟨u, hu, hj, hs, h.trans inter_subset_right,
    lt_of_le_of_lt (measure_mono (sdiff_subset_sdiff_left (h.trans inter_subset_left))) hvε⟩

theorem exists_isOpen_jordanSet_inner (hs : IsOpen s) (hfin : μ s ≠ ∞) (hε : ε ≠ 0) :
    ∃ u, IsOpen u ∧ JordanSet μ u ∧ closure u ⊆ s ∧ μ (s \ u) < ε := by
  obtain ⟨K, hKs, hK, hKε⟩ := hs.measurableSet.exists_isCompact_sdiff_lt hfin hε
  obtain ⟨u, hu, hj, hK, hus⟩ := exists_isOpen_jordanSet μ hK hs hKs
  exact ⟨u, hu, hj, hus, lt_of_le_of_lt (measure_mono (sdiff_subset_sdiff_right hK)) hKε⟩

end OAI.Probability.Langlands
