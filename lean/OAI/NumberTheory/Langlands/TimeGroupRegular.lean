module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure

/-! Regularity of `kappa`. -/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

theorem regular_of_isHaar [LocallyCompactSpace G] [SigmaCompactSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : Regular μ := by
  have h : μ = haarScalarFactor μ haar • haar := by
    ext s _
    rw [← inter_univ s, ← iUnion_compactCovering G, inter_iUnion]
    have hm : Monotone fun n ↦ s ∩ compactCovering G n :=
      fun _ _ hab ↦ inter_subset_inter Subset.rfl (compactCovering_subset G hab)
    rw [hm.measure_iUnion, hm.measure_iUnion]
    exact iSup_congr fun n ↦ measure_isMulInvariant_eq_smul_of_isCompact_closure μ haar
      ((isCompact_compactCovering G n).closure_of_subset inter_subset_right)
  rw [h]
  infer_instance

instance [CompactSpace G] : Regular (TimeGroup.kappa G) :=
  regular_of_isHaar _

end OAI.NumberTheory.Langlands
