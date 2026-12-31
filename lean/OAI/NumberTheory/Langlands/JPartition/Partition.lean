module

public import OAI.Probability.Langlands.JordanApproximation

/-! Exact finite Jordan partitions, existence with small mesh. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

/-- Exact finite partition by Jordan sets. Empty cells allowed. -/
structure JPartition (μ : Measure X) (s : Set X) where
  ι : Type
  [fintype : Fintype ι]
  cell : ι → Set X
  jordanSet_cell : ∀ i, JordanSet μ (cell i)
  disjoint_cell : Pairwise fun i j ↦ Disjoint (cell i) (cell j)
  iUnion_cell : (⋃ i, cell i) = s

attribute [instance] JPartition.fintype

namespace JPartition

open Probability.Langlands

variable {μ : Measure X} {ν : Measure Y} {s : Set X} {t : Set Y}

theorem cell_subset (D : JPartition μ s) (i) : D.cell i ⊆ s :=
  (subset_iUnion D.cell i).trans (subset_of_eq D.iUnion_cell)

theorem jordanSet (D : JPartition μ s) : JordanSet μ s :=
  D.iUnion_cell ▸ JordanSet.iUnion D.jordanSet_cell

/-- Product partition. -/
abbrev prod [SFinite ν] (D : JPartition μ s) (E : JPartition ν t) :
    JPartition (μ.prod ν) (s ×ˢ t) where
  ι := D.ι × E.ι
  cell i := D.cell i.1 ×ˢ E.cell i.2
  jordanSet_cell _ := (D.jordanSet_cell _).prod (E.jordanSet_cell _)
  disjoint_cell := by
    intro i j hne
    apply disjoint_left.mpr
    intro z hi hj
    apply hne
    apply Prod.ext
    · exact by_contradiction fun h ↦ disjoint_left.mp (D.disjoint_cell h) hi.1 hj.1
    · exact by_contradiction fun h ↦ disjoint_left.mp (E.disjoint_cell h) hi.2 hj.2
  iUnion_cell := by rw [iUnion_prod, D.iUnion_cell, E.iUnion_cell]

theorem exists_mesh [OpensMeasurableSpace X] [T2Space X] [LocallyCompactSpace X] [SFinite μ]
    (hs : JordanSet μ s) (P : Set X → Prop)
    (h : ∀ x ∈ closure s, ∃ t ∈ 𝓝 x, ∀ u ⊆ t, P u) :
    ∃ D : JPartition μ s, ∀ i, P (closure (D.cell i)) := by
  classical
  choose t ht hP using (fun x : closure s ↦ h x x.property)
  choose u ho hj hx hu using fun x ↦ exists_isOpen_jordanSet_mem μ (ht x)

  obtain ⟨F, hF⟩ := hs.isCompact_closure.elim_finite_subcover u ho (fun x hm ↦
    mem_iUnion.mpr ⟨⟨x, hm⟩, hx _⟩)
  let e := (Fintype.equivFin (↥F)).symm
  let g := fun i ↦ s ∩ u (e i)
  have hg (i) : JordanSet μ (g i) := hs.inter (hj _)
  refine ⟨{ ι := Fin (Fintype.card (↥F))
            cell := disjointed g
            jordanSet_cell := ?_
            disjoint_cell := disjoint_disjointed g
            iUnion_cell := ?_ }, fun i ↦ hP (e i) _
              ((closure_mono ((disjointed_subset g i).trans inter_subset_right)).trans (hu _))⟩
  · intro i
    have hg' : JordanSet μ (⋃ j, ⋃ _ : j < i, g j) :=
      .biUnion (finite_Iio i) (fun _ _ ↦ hg _)
    simpa only [sdiff_eq, compl_iUnion, disjointed_eq_inter_compl] using (hg i).sdiff hg'
  · rw [iUnion_disjointed]
    apply subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left)
    intro x hx
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hF (subset_closure hx))
    refine mem_iUnion.mpr ⟨e.symm ⟨j, hj⟩, hx, ?_⟩
    rwa [Equiv.apply_symm_apply]

end JPartition

end OAI.NumberTheory.Langlands
