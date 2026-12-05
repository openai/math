module

import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace OAI

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

open UniformSpace

lemma vol_polishSpace (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] : PolishSpace X := by
  let := metrizableSpaceMetric X
  let e : X → Completion X := (↑)
  have he : IsDenseEmbedding e := Completion.isDenseEmbedding_coe
  have hr : IsOpen (range e) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨K, hK, hn⟩ := exists_compact_mem_nhds x
    have h := he.closure_image_mem_nhds hn
    rw [(hK.image he.continuous).isClosed.closure_eq] at h
    exact mem_of_superset h (image_subset_range _ _)
  have := hr.polishSpace
  exact he.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

end Yamabe.Manifolds

end

end

end OAI
