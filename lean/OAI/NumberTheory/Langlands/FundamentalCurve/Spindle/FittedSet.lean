module

public import OAI.MeasureTheory.Langlands.Continuity
public import OAI.NumberTheory.Langlands.Meter.Cell
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Joint approximation by continuity events (cf `../../LimitOps`)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology TopologicalSpace Set
open scoped symmDiff

variable {E : Type} [MeasurableSpace E] [TopologicalSpace E]

/-- Approximation of an event by continuity events. -/
structure FittedSet (μ : Measure E) (u : ℕ → Set E) (s : Set E) : Prop where
  meas : MeasurableSet s
  continuity : ∀ i, u i ∈ continuityAlg μ
  approach : Tendsto (fun i => μ.real (u i ∆ s)) atTop (𝓝 0)

lemma fit_set [PseudoMetrizableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {s} (hs : MeasurableSet s) :
    ∃ u, FittedSet μ u s := by
  let C := continuityAlg μ
  have a := continuityAlg.alg μ
  have d : Dense (SetLike.coe ⁻¹' C : Set (MeasuredSets μ)) :=
    dense_of_generateFrom_isSetRing a.isSetRing
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr a.univ_mem, by simp⟩
      (continuityAlg.gen μ).symm
  obtain ⟨u,hu,h⟩ := mem_closure_iff_seq_limit.mp (d ⟨s,hs⟩)
  exact ⟨fun i => u i, hs, hu, tendsto_iff_dist_tendsto_zero.mp h⟩

namespace FittedSet

variable {μ ν : Measure E} {u : ℕ → Set E} {s : Set E}

lemma mono [IsFiniteMeasure μ] (h : FittedSet μ u s) (e : ν ≤ μ) :
    FittedSet ν u s :=
  ⟨h.meas,fun i => ⟨(h.continuity i).1,nonpos_iff_eq_zero.mp
    ((e _).trans_eq (h.continuity i).2)⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.approach
      (fun _ => measureReal_nonneg) (fun _ => ENNReal.toReal_mono (measure_ne_top _ _) (e _))⟩

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma left (h : FittedSet (μ+ν) u s) : FittedSet μ u s := h.mono (fun s => by simp)
lemma right (h : FittedSet (μ+ν) u s) : FittedSet ν u s := h.mono (fun s => by simp)

lemma mass (h : FittedSet μ u s) : Tendsto (fun i => μ.real (u i)) atTop (𝓝 (μ.real s)) := by
  have b (x y : Set E) : μ.real x - μ.real y ≤ μ.real (x ∆ y) := by
    have e (z : Set E) : z ∆ ∅ = z := by ext; simp [Set.mem_symmDiff]
    simpa [e,sub_le_iff_le_add] using measureReal_symmDiff_le (μ := μ) (s := x) (t := y) ∅
  refine tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h.approach (fun _ => dist_nonneg) (fun i => ?_))
  rw [Real.dist_eq, abs_le, neg_le, neg_sub]
  exact ⟨by rw [symmDiff_comm]; exact b .., b ..⟩

lemma cell {R : Type} [Lattice R] [BoundedOrder R] [Ranked R] [MetricSpace R] [RankMetric R]
    {m : Meter R E} (h : FittedSet m.measure u s) :
    Tendsto (fun i => m.cell (u i)) atTop (𝓝 (m.cell s)) :=
  tendsto_iff_dist_tendsto_zero.mpr (h.approach.congr fun i =>
    ((dist_eq_rdist ..).trans (m.rdist_cell (h.continuity i).1 h.meas)).symm)

lemma preimage {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [BorelSpace E]
    {p : Measure X} {f : X → E} (h : FittedSet (p.map f) u s) (k : Continuous f) :
    FittedSet p (fun i => f ⁻¹' u i) (f ⁻¹' s) :=
  ⟨k.measurable h.meas,fun i => continuityAlg.preimage _ k k.measurable (h.continuity i),
    h.approach.congr fun i => congrArg ENNReal.toReal
      (Measure.map_apply k.measurable ((h.continuity i).1.symmDiff h.meas))⟩

end FittedSet

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
