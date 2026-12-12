module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Support transport used for rescaling and place formulas. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open Tensor Tensor.Flat Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open MeasureTheory ProbabilityTheory Arith EmbeddingLaw TopologicalSpace VolumeComparison
attribute [local instance] Arith.primes_fact

/-- Adapted from `OAI.NumberTheory.Transcendence.Arcs.T.Measure` (`support_range`). -/
lemma support_map {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β]
    [SecondCountableTopology α] [CompactSpace α] [T2Space β]
    (μ : Measure α) {f : α → β} (hf : Continuous f) :
    (μ.map f).support = f '' μ.support := by
  have cl : IsClosed (f '' μ.support) :=
    (Measure.isClosed_support.isCompact.image hf).isClosed
  refine le_antisymm (Measure.support_subset_of_isClosed cl ?_) ?_
  · rw [mem_ae_map_iff hf.measurable.aemeasurable cl.measurableSet]
    exact mem_of_superset Measure.support_mem_ae (Set.subset_preimage_image ..)
  · rintro _ ⟨x,hx,rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hfx hu
    rw [Measure.map_apply hf.measurable hu.measurableSet]
    exact (Measure.mem_support_iff_forall _).mp hx _ (hf.continuousAt (hu.mem_nhds hfx))

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
