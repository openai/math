module

public import Mathlib.MeasureTheory.Measure.Prod

/-! # Jordan sets
Actual measurable representatives with compact closure and null frontier.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

/-- A measurable precompact set with null frontier. -/
structure JordanSet (μ : Measure X) (s : Set X) : Prop where
  measurableSet : MeasurableSet s
  isCompact_closure : IsCompact (closure s)
  measure_frontier : μ (frontier s) = 0

namespace JordanSet

variable {μ : Measure X} {ν : Measure Y} {s t : Set X}

theorem measure_lt_top [IsFiniteMeasureOnCompacts μ] (hs : JordanSet μ s) : μ s < ∞ :=
  lt_of_le_of_lt (measure_mono subset_closure) hs.isCompact_closure.measure_lt_top

theorem ae_notMem_frontier (hs : JordanSet μ s) : ∀ᵐ x ∂μ, x ∉ frontier s := by
  simpa [ae_iff] using hs.measure_frontier

theorem closure_ae_eq (hs : JordanSet μ s) : closure s =ᵐ[μ] s := by
  filter_upwards [hs.ae_notMem_frontier] with x hx
  exact propext ⟨fun h ↦ interior_subset (by_contradiction fun h' ↦ hx ⟨h, h'⟩),
    fun h ↦ subset_closure h⟩

theorem interior_ae_eq (hs : JordanSet μ s) : interior s =ᵐ[μ] s := by
  filter_upwards [hs.ae_notMem_frontier] with x hx
  exact propext ⟨fun h ↦ interior_subset h,
    fun h ↦ by_contradiction fun h' ↦ hx ⟨subset_closure h, h'⟩⟩

theorem measure_closure (hs : JordanSet μ s) : μ (closure s) = μ s :=
  measure_congr hs.closure_ae_eq

theorem measure_interior (hs : JordanSet μ s) : μ (interior s) = μ s :=
  measure_congr hs.interior_ae_eq

theorem empty : JordanSet μ ∅ := ⟨.empty, by simp, by simp⟩

theorem univ [CompactSpace X] : JordanSet μ univ :=
  ⟨.univ, by rw [closure_univ]; exact isCompact_univ, by simp⟩

theorem union (hs : JordanSet μ s) (ht : JordanSet μ t) : JordanSet μ (s ∪ t) where
  measurableSet := hs.measurableSet.union ht.measurableSet
  isCompact_closure := by rw [closure_union]; exact hs.isCompact_closure.union ht.isCompact_closure
  measure_frontier := measure_mono_null (frontier_union_subset s t)
    (measure_union_null (measure_mono_null inter_subset_left hs.measure_frontier)
      (measure_mono_null inter_subset_right ht.measure_frontier))

theorem biUnion {ι : Type*} {u : Set ι} (hu : u.Finite) {s : ι → Set X}
    (hs : ∀ i ∈ u, JordanSet μ (s i)) : JordanSet μ (⋃ i ∈ u, s i) := by
  induction u, hu using Set.Finite.induction_on with
  | empty => simpa only [biUnion_empty] using (empty (μ := μ))
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact (hs _ (mem_insert _ _)).union (ih fun i hi ↦ hs i (mem_insert_of_mem _ hi))

theorem biUnion_finset {ι : Type*} {u : Finset ι} {s : ι → Set X}
    (hs : ∀ i ∈ u, JordanSet μ (s i)) : JordanSet μ (⋃ i ∈ u, s i) :=
  biUnion u.finite_toSet hs

theorem iUnion {ι : Type*} [Finite ι] {s : ι → Set X} (hs : ∀ i, JordanSet μ (s i)) :
    JordanSet μ (⋃ i, s i) := by
  rw [← biUnion_univ]
  exact biUnion (finite_univ) fun i _ ↦ hs i

theorem inter' (hs : JordanSet μ s) (ht : MeasurableSet t) (ht' : μ (frontier t) = 0) :
    JordanSet μ (s ∩ t) where
  measurableSet := hs.measurableSet.inter ht
  isCompact_closure := hs.isCompact_closure.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_left)
  measure_frontier := measure_mono_null (frontier_inter_subset s t)
    (measure_union_null (measure_mono_null inter_subset_left hs.measure_frontier)
      (measure_mono_null inter_subset_right ht'))

theorem inter (hs : JordanSet μ s) (ht : JordanSet μ t) : JordanSet μ (s ∩ t) :=
  hs.inter' ht.measurableSet ht.measure_frontier

theorem sdiff (hs : JordanSet μ s) (ht : JordanSet μ t) : JordanSet μ (s \ t) :=
  hs.inter' (t := tᶜ) ht.measurableSet.compl (by rw [frontier_compl]; exact ht.measure_frontier)

theorem prod [SFinite ν] (hs : JordanSet μ s) {t : Set Y} (ht : JordanSet ν t) :
    JordanSet (μ.prod ν) (s ×ˢ t) where
  measurableSet := hs.measurableSet.prod ht.measurableSet
  isCompact_closure := by
    rw [closure_prod_eq]
    exact hs.isCompact_closure.prod ht.isCompact_closure
  measure_frontier := by
    rw [frontier_prod_eq]
    exact measure_union_null (by rw [Measure.prod_prod, ht.measure_frontier, mul_zero])
      (by rw [Measure.prod_prod, hs.measure_frontier, zero_mul])

theorem preimage' (hs : JordanSet μ s) {f : Y → X} (hf : Continuous f)
    (hμ : Measure.QuasiMeasurePreserving f ν μ)
    (hc : IsCompact (f ⁻¹' closure s)) : JordanSet ν (f ⁻¹' s) where
  measurableSet := hs.measurableSet.preimage hμ.measurable
  isCompact_closure := hc.of_isClosed_subset isClosed_closure
    (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hf))
  measure_frontier := measure_mono_null (hf.frontier_preimage_subset s)
    (hμ.preimage_null hs.measure_frontier)

theorem preimage (hs : JordanSet μ s) (e : Y ≃ₜ X) (he : Measure.QuasiMeasurePreserving e ν μ) :
    JordanSet ν (e ⁻¹' s) :=
  hs.preimage' e.continuous he (e.isCompact_preimage.mpr hs.isCompact_closure)

variable [OpensMeasurableSpace X]

theorem interior (hs : JordanSet μ s) : JordanSet μ (interior s) where
  measurableSet := isOpen_interior.measurableSet
  isCompact_closure := hs.isCompact_closure.of_isClosed_subset isClosed_closure
    (closure_mono interior_subset)
  measure_frontier := measure_mono_null frontier_interior_subset hs.measure_frontier

theorem closure (hs : JordanSet μ s) : JordanSet μ (closure s) where
  measurableSet := isClosed_closure.measurableSet
  isCompact_closure := by rw [closure_closure]; exact hs.isCompact_closure
  measure_frontier := measure_mono_null frontier_closure_subset hs.measure_frontier

end JordanSet

end OAI.NumberTheory.Langlands
