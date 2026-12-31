module

public import OAI.NumberTheory.Langlands.JordanSet.Set
public import OAI.NumberTheory.Langlands.TimeGroup.Measure

/-! Jordan sets and elementary rectangles in time group. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

open TimeGroup Multiplicative

section Interval

variable {a b : ℝ}

theorem jordanSet_Icc : JordanSet volume (Icc a b) := by
  by_cases h : a ≤ b
  · refine ⟨measurableSet_Icc, isCompact_Icc.closure, ?_⟩
    rw [frontier_Icc h]
    exact ((finite_singleton b).insert a).measure_zero _
  · rw [Icc_eq_empty h]; exact .empty

theorem TimeGroup.jordanSet_toAdd_Icc :
    JordanSet volume (toAdd ⁻¹' Icc a b) :=
  jordanSet_Icc

theorem jordanSet_Ioc : JordanSet volume (Ioc a b) := by
  by_cases h : a < b
  · refine ⟨measurableSet_Ioc, ?_, ?_⟩
    · exact isCompact_Icc.closure_of_subset Ioc_subset_Icc_self
    · rw [frontier_Ioc h]; exact ((finite_singleton b).insert a).measure_zero _
  · rw [Ioc_eq_empty h]; exact .empty

theorem TimeGroup.jordanSet_toAdd_Ioc :
    JordanSet volume (toAdd ⁻¹' Ioc a b) :=
  jordanSet_Ioc

theorem jordanSet_Ico : JordanSet volume (Ico a b) := by
  by_cases h : a < b
  · refine ⟨measurableSet_Ico, ?_, ?_⟩
    · exact isCompact_Icc.closure_of_subset Ico_subset_Icc_self
    · rw [frontier_Ico h]; exact ((finite_singleton b).insert a).measure_zero _
  · rw [Ico_eq_empty h]; exact .empty

theorem TimeGroup.jordanSet_toAdd_Ico :
    JordanSet volume (toAdd ⁻¹' Ico a b) :=
  jordanSet_Ico

theorem jordanSet_Ioo : JordanSet volume (Ioo a b) := by
  by_cases h : a < b
  · refine ⟨measurableSet_Ioo, ?_, ?_⟩
    · exact isCompact_Icc.closure_of_subset Ioo_subset_Icc_self
    · rw [frontier_Ioo h]; exact ((finite_singleton b).insert a).measure_zero _
  · rw [Ioo_eq_empty h]; exact .empty

theorem TimeGroup.jordanSet_toAdd_Ioo :
    JordanSet volume (toAdd ⁻¹' Ioo a b) :=
  jordanSet_Ioo

end Interval

namespace JordanSet

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {s : Set X}

theorem preimage_mul_left [μ.IsMulLeftInvariant] (hs : JordanSet μ s) (x : X) :
    JordanSet μ ((x * ·) ⁻¹' s) :=
  hs.preimage (Homeomorph.mulLeft x) (measurePreserving_mul_left μ x).quasiMeasurePreserving

theorem preimage_mul_right [μ.IsMulRightInvariant] (hs : JordanSet μ s) (x : X) :
    JordanSet μ ((· * x) ⁻¹' s) :=
  hs.preimage (Homeomorph.mulRight x) (measurePreserving_mul_right μ x).quasiMeasurePreserving

theorem preimage_inv [μ.IsInvInvariant] (hs : JordanSet μ s) :
    JordanSet μ (Inv.inv ⁻¹' s) :=
  hs.preimage (Homeomorph.inv X) (Measure.measurePreserving_inv μ).quasiMeasurePreserving

end JordanSet

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

theorem JordanSet.time_prod {s : Set (Multiplicative ℝ)} {t : Set G}
    (hs : JordanSet volume s) (ht : JordanSet (haarProb G) t) :
    JordanSet (kappa G) (s ×ˢ t) :=
  hs.prod ht

namespace TimeGroup

open Langlands

/-- Elementary open rectangular set with Jordan patch in the labels. -/
def IsOpenRect (s : Set (TimeGroup G)) : Prop :=
  ∃ a b : ℝ, ∃ t : Set G, IsOpen t ∧ JordanSet (haarProb G) t ∧
    s = (toAdd ⁻¹' Ioo a b) ×ˢ t

variable {s : Set (TimeGroup G)}

theorem IsOpenRect.isOpen (h : IsOpenRect s) : IsOpen s := by
  obtain ⟨_, _, _, ht, _, rfl⟩ := h
  exact (isOpen_Ioo.preimage continuous_id.toAdd).prod ht

theorem IsOpenRect.jordanSet (h : IsOpenRect s) : JordanSet (kappa G) s := by
  obtain ⟨_, _, _, _, ht, rfl⟩ := h
  exact jordanSet_toAdd_Ioo.time_prod ht

end TimeGroup

end OAI.NumberTheory.Langlands
