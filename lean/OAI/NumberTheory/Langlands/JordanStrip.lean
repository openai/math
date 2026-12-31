module

public import OAI.NumberTheory.Langlands.JordanSet.Set
public import OAI.NumberTheory.Langlands.Profile.Basic

/-! Jordan property and lower semicontinuity of strips. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

open TimeGroup

theorem continuousAt_indicator {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Zero Y] {f : X → Y} {x : X} {s : Set X}
    (hf : ContinuousAt f x) (hx : x ∉ frontier s) : ContinuousAt (s.indicator f) x := by
  have h : x ∈ (frontier s)ᶜ := hx
  rw [compl_frontier_eq_union_interior] at h
  rcases h with h | h
  · apply hf.congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
    exact indicator_of_mem hy _
  · have : ContinuousAt (fun _ : X ↦ (0 : Y)) x := continuousAt_const
    apply this.congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
    exact indicator_of_notMem hy _

namespace Profile

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] {s : Set (TimeGroup G)}

theorem lowerSemicontinuous_strip (hs : IsOpen s)
    {hm : MeasurableSet s} {hc : IsCompact (closure s)} (c : ℝ≥0) :
    LowerSemicontinuous (strip hm hc c) :=
  hs.lowerSemicontinuous_indicator c.2

theorem upperSemicontinuous_strip (hs : IsClosed s)
    {hm : MeasurableSet s} {hc : IsCompact (closure s)} (c : ℝ≥0) :
    UpperSemicontinuous (strip hm hc c) :=
  hs.upperSemicontinuous_indicator c.2

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

theorem jordan_strip (hs : JordanSet (kappa G) s) (c : ℝ≥0) :
    Jordan (strip hs.measurableSet hs.isCompact_closure c) :=
  hs.ae_notMem_frontier.mono fun _ hx ↦ continuousAt_indicator continuousAt_const hx

theorem Jordan.restrict {f : Profile G} (hf : f.Jordan) (hs : JordanSet (kappa G) s) :
    (f.restrict hs.measurableSet).Jordan :=
  (Eventually.and hf hs.ae_notMem_frontier).mono fun _ hx ↦ continuousAt_indicator hx.1 hx.2

end Profile

end OAI.NumberTheory.Langlands
