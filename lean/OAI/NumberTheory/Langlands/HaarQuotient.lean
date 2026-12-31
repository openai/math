module

public import OAI.MeasureTheory.Langlands.LeftMk
public import OAI.NumberTheory.Langlands.HaarDiscrete

/-!
# Quotient measure on cosets for unimodular subgroup

If `IsQHaar i dh dg ν` (e.g. `ν := qHaar i dh dg`), use `ν.map (leftMk i.range)`.
This is independent of the model ν, and conversely determines the class of models.
-/

public section

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Type*} [Group H] {i : H →* G} {dg ν ν' : Measure G}

namespace IsQHaar

open MeasureTheory.Langlands

variable [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [Unimodular H]
  {dh : Measure H} [IsHaarMeasure dh]

lemma quot_unique (h : IsQHaar i dh dg ν) (h' : IsQHaar i dh dg ν') (hi : IsClosedEmbedding i) :
    ν.map (leftMk i.range) = ν'.map (leftMk i.range) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_leftMk _), lintegral_map hf (measurable_leftMk _)]
  exact (h.unique h' hi (hf.comp (measurable_leftMk _)).stronglyMeasurable
    (qEquivariant_iff.mpr (by simp))).lintegral_eq

lemma iff_quot (h : IsQHaar i dh dg ν) (hi : IsClosedEmbedding i) (ν' : Measure G) :
    IsQHaar i dh dg ν' ↔ ν'.map (leftMk i.range) = ν.map (leftMk i.range) := by
  refine ⟨fun h' => h'.quot_unique h hi, fun he => ⟨?_⟩⟩
  intro f hf
  let F g := ∫⁻ x, f (i x * g) ∂dh
  let f' (q : G ⧸ i.range) := F (leftOut q)
  have heq g : f' (leftMk i.range g) = F g := by
    obtain ⟨x, hx⟩ := leftMk_eq_range.mp (leftMk_leftOut (leftMk i.range g))
    unfold f'
    rw [← hx]
    exact qEquivariant_iff.mp (qEquivariant_lintegral f) x g
  have m : Measurable f' := by
    apply measurable_comp_leftMk.mp
    simp_rw [heq]
    exact Measurable.lintegral_prod_right (hf.comp
      ((hi.continuous.measurable.comp measurable_snd).mul measurable_fst))
  rw [h.lintegral hf]
  change ∫⁻ g, F g ∂ν = ∫⁻ g, F g ∂ν'
  simp_rw [← heq, ← lintegral_map m (measurable_leftMk _)]
  rw [he]

variable [IsHaarMeasure dg]

open scoped Pointwise in
lemma quot_locallyFinite (h : IsQHaar i dh dg ν) (hi : IsClosedEmbedding i) :
    IsLocallyFiniteMeasure (ν.map (leftMk i.range)) := by
  have : IsClosed (i.range : Set G) := hi.isClosed_range
  have := borelSpace_quot i.range
  constructor
  intro q
  obtain ⟨g, rfl⟩ := leftMk_surjective _ q
  obtain ⟨K, hK, hn⟩ := exists_compact_mem_nhds g
  refine ⟨_, (isOpenMap_leftMk _).image_mem_nhds hn, ?_⟩
  rw [Measure.map_apply (measurable_leftMk _) (hK.image (continuous_leftMk _)).measurableSet]
  refine lt_of_le_of_lt (measure_mono ?_) (h.saturate_lt_top hi.continuous hK)
  rintro x ⟨k, hk, hkx⟩
  obtain ⟨a, ha⟩ := leftMk_eq_range.mp hkx.symm
  exact ⟨_, ⟨a, rfl⟩, k, hk, ha⟩

lemma quot_openPos (h : IsQHaar i dh dg ν) (hi : IsClosedEmbedding i) :
    IsOpenPosMeasure (ν.map (leftMk i.range)) := by
  rw [h.quot_unique (isQHaar_qHaar hi dh dg) hi]
  have := qHaar_openPos hi dh dg
  have : IsClosed (i.range : Set G) := hi.isClosed_range
  have := borelSpace_quot i.range
  constructor
  rintro U ho ⟨q, hq⟩
  obtain ⟨g, rfl⟩ := leftMk_surjective _ q
  rw [Measure.map_apply (measurable_leftMk _) ho.measurableSet]
  exact ((ho.preimage (continuous_leftMk _)).measure_pos _ ⟨g, hq⟩).ne'

lemma quot_map (h : IsQHaar i dh dg ν) (hi : IsClosedEmbedding i) (g : G) :
    (ν.map (leftMk i.range)).map (g • ·) =
    modularCharacter g⁻¹ • ν.map (leftMk i.range) := by
  have : IsClosed (i.range : Set G) := hi.isClosed_range
  have := borelSpace_quot i.range
  apply Measure.ext_of_lintegral
  intro f hf
  have m : Measurable (fun q : G ⧸ i.range => g • q) := (continuous_const_smul g).measurable
  rw [lintegral_map hf m, lintegral_map (hf.fun_comp m) (measurable_leftMk _),
    lintegral_smul_measure, lintegral_map hf (measurable_leftMk _)]
  have e := (h.right hi (hf.comp (measurable_leftMk _)).stronglyMeasurable
    (qEquivariant_iff.mpr (by simp)) g⁻¹).lintegral_eq
  simpa only [Function.comp_apply, leftMk_mul_right, inv_inv, ENNReal.smul_def, smul_eq_mul,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top] using e

lemma quot_preserving [Unimodular G] (h : IsQHaar i dh dg ν) (hi : IsClosedEmbedding i) (g : G) :
    MeasurePreserving (g • ·) (ν.map (leftMk i.range)) (ν.map (leftMk i.range)) := by
  have : IsClosed (i.range : Set G) := hi.isClosed_range
  have := borelSpace_quot i.range
  exact ⟨(continuous_const_smul g).measurable, by simp [h.quot_map hi]⟩

end IsQHaar

namespace IsDQHaar

lemma quot_unique (h : IsDQHaar i dg ν) (h' : IsDQHaar i dg ν') (hi : DiscreteEmbedding i) :
    ν.map (leftMk i.range) = ν'.map (leftMk i.range) := by
  have := hi.countable
  haar_discretize H
  exact h.isQHaar.quot_unique h'.isQHaar hi.isClosedEmbedding

lemma iff_quot (h : IsDQHaar i dg ν) (hi : DiscreteEmbedding i) (ν' : Measure G) :
    IsDQHaar i dg ν' ↔ ν'.map (leftMk i.range) = ν.map (leftMk i.range) := by
  have := hi.countable
  haar_discretize H
  rw [← h.isQHaar.iff_quot hi.isClosedEmbedding ν']
  exact ⟨fun x => x.isQHaar, fun x => x.isDQHaar⟩

variable [IsHaarMeasure dg]

lemma quot_locallyFinite (h : IsDQHaar i dg ν) (hi : DiscreteEmbedding i) :
    IsLocallyFiniteMeasure (ν.map (leftMk i.range)) := by
  have := hi.countable
  haar_discretize H
  exact h.isQHaar.quot_locallyFinite hi.isClosedEmbedding

lemma quot_openPos (h : IsDQHaar i dg ν) (hi : DiscreteEmbedding i) :
    IsOpenPosMeasure (ν.map (leftMk i.range)) := by
  have := hi.countable
  haar_discretize H
  exact h.isQHaar.quot_openPos hi.isClosedEmbedding

lemma quot_map (h : IsDQHaar i dg ν) (hi : DiscreteEmbedding i) (g : G) :
    (ν.map (leftMk i.range)).map (g • ·) =
    modularCharacter g⁻¹ • ν.map (leftMk i.range) := by
  have := hi.countable
  haar_discretize H
  exact h.isQHaar.quot_map hi.isClosedEmbedding g

lemma quot_preserving [Unimodular G] (h : IsDQHaar i dg ν) (hi : DiscreteEmbedding i) (g : G) :
    MeasurePreserving (g • ·) (ν.map (leftMk i.range)) (ν.map (leftMk i.range)) := by
  have := hi.countable
  haar_discretize H
  exact h.isQHaar.quot_preserving hi.isClosedEmbedding g

end IsDQHaar

end OAI.NumberTheory.Langlands
