module

public import OAI.NumberTheory.Langlands.TimeGroup.Open

/-! Restriction to an open subgroup. -/

public section

open MeasureTheory MeasureTheory.Measure Set

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands Langlands

variable {K : Type*} [Group K] [TopologicalSpace K] (H : OpenSubgroup K)
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem index_smul_comap_haarProb :
    H.index • (haarProb K).comap H.subtypeₜ = haarProb H := by
  have m : MeasurableEmbedding H.subtypeₜ :=
    H.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hm : IsMulLeftInvariant ((haarProb K).comap H.subtypeₜ) :=
    IsMulLeftInvariant.comap (f := H.subtypeₜ.toMonoidHom) _ m
  have : IsProbabilityMeasure (H.index • (haarProb K).comap H.subtypeₜ) := by
    have : H.toSubgroup.FiniteIndex := _root_.Subgroup.finiteIndex_of_finite_quotient
    constructor
    have ran : range H.subtypeₜ = (H : Set K) := Subtype.range_val
    rw [Measure.smul_apply, m.comap_apply, image_univ, ran, nsmul_eq_mul]
    exact (Subgroup.index_mul_measure H.toSubgroup H.isOpen.measurableSet _).trans measure_univ
  have : IsMulLeftInvariant (H.index • (haarProb K).comap H.subtypeₜ) := by
    rw [← Nat.cast_smul_eq_nsmul ENNReal]
    infer_instance
  exact eq_haarProb _

namespace TimeGroup

@[simp] theorem subMeasure_kappa :
    subMeasure H (kappa K) = kappa H := by
  symm
  apply Measure.prod_eq
  intro s t _ _
  have m : MeasurableEmbedding H.subtypeₜ :=
    H.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have im : incl H '' (s ×ˢ t) = s ×ˢ (H.subtypeₜ '' t) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, he⟩
      rw [← he]
      exact ⟨hx, y, hy, rfl⟩
    · rintro ⟨hx, z, hz, rfl⟩
      exact ⟨(x, z), ⟨hx, hz⟩, rfl⟩
  rw [subMeasure, Measure.smul_apply, (measurableEmbedding_incl H).comap_apply, im,
      kappa, prod_prod, ← index_smul_comap_haarProb H, Measure.smul_apply, m.comap_apply,
      mul_smul_comm]

variable {E : Type*} [NormedAddCommGroup E]

omit [IsTopologicalGroup K] [CompactSpace K] in
theorem integral_subMeasure [NormedSpace ℝ E]
    (μ : Measure (TimeGroup K)) (f : TimeGroup H → E) :
    ∫ z, f z ∂subMeasure H μ = H.index • ∫ z, extend H f z ∂μ := by
  rw [subMeasure, ← Nat.cast_smul_eq_nsmul ENNReal, integral_smul_measure,
      ENNReal.toReal_natCast, Nat.cast_smul_eq_nsmul]
  have h := (measurableEmbedding_incl H).integral_map
    (μ := μ.comap (incl H)) (extend H f)
  rw [(measurableEmbedding_incl H).map_comap,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz ↦ extend_eq_zero H f (mt (mem_range_incl H z).mpr hz))] at h
  simp only [extend_incl] at h
  rw [h]

omit [IsTopologicalGroup K] [CompactSpace K] in
theorem integrable_subMeasure {μ : Measure (TimeGroup K)} {f : TimeGroup H → E}
    (h : Integrable (extend H f) μ) :
    Integrable f (subMeasure H μ) := by
  rw [subMeasure, ← Nat.cast_smul_eq_nsmul ENNReal]
  apply Integrable.smul_measure _ (by simp)
  have h' : Integrable (extend H f) ((μ.comap (incl H)).map (incl H)) := by
    rw [(measurableEmbedding_incl H).map_comap]
    exact h.restrict
  simpa only [Function.comp_def, extend_incl] using
    (measurableEmbedding_incl H).integrable_map_iff.mp h'

end TimeGroup
end OAI.NumberTheory.Langlands
