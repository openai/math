module

public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Weak limit tools. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky


variable {X Y ι : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {u : ι → ProbabilityMeasure X} {m : ProbabilityMeasure X} {l : Filter ι}

lemma exists_weak (p : Ultrafilter ι) (u : ι → ProbabilityMeasure X) :
    ∃ m, Tendsto u p (𝓝 m) := by
  let : Nonempty (ProbabilityMeasure X) := (p.map u).toFilter.nonempty_of_neBot
  exact ⟨_, (p.map u).le_nhds_lim⟩

lemma weak_test (hu : Tendsto u l (𝓝 m)) {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ x, f x ∂(u i).toMeasure) l (𝓝 (∫ x, f x ∂m.toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu (.mkOfCompact ⟨_,hf⟩)

lemma weak_closed [l.NeBot] (hu : Tendsto u l (𝓝 m)) {s : Set X} (hs : IsClosed s)
    (h : ∀ᶠ i in l, ∀ᵐ x ∂(u i).toMeasure, x ∈ s) : ∀ᵐ x ∂m.toMeasure, x ∈ s := by
  let := TopologicalSpace.metrizableSpaceMetric X
  have hlo := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hu hs.isOpen_compl
  exact ae_iff.mpr (nonpos_iff_eq_zero.mp (hlo.trans_eq
    ((liminf_congr (h.mono fun _ hi => ae_iff.mp hi)).trans (liminf_const 0))))

lemma weak_map [TopologicalSpace.MetrizableSpace Y] [l.NeBot]
    (hu : Tendsto u l (𝓝 m)) {f : X → Y} (hf : Continuous f) {ν : Measure Y}
    (h : ∀ᶠ i in l, (u i).toMeasure.map f = ν) : m.toMeasure.map f = ν := by
  let := TopologicalSpace.metrizableSpaceMetric Y
  have hu' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous u m hu hf
  obtain ⟨i, hi⟩ := h.exists
  have hu'' : Tendsto (fun j => (u j).map f)
      l (𝓝 ((u i).map f)) := by
    refine tendsto_const_nhds.congr' ?_
    exact h.mono fun j hj => ProbabilityMeasure.toMeasure_injective (hi.trans hj.symm)
  exact (congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hu' hu'')).trans hi

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
