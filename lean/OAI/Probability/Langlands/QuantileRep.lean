module

public import OAI.Probability.Langlands.Quantile

/-!
# Quantile uniqueness

* Monotone on a.e. pairs ⇒ agrees a.e. with quantile of own law.
* Pointwise equality at left continuity points.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace OAI.Probability.Langlands

section

variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P] {X Y : α → ℝ}

/-- If the variables never cross and laws are ordered stochastically, then variables
are ordered a.e. -/
lemma ae_le_of_coupled (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hc : ∀ᵐ a ∂P, ∀ᵐ b ∂P, X b < X a → Y b ≤ Y a)
    (hl : ∀ t, (P.map X) (Ioi t) ≤ (P.map Y) (Ioi t)) :
    X ≤ᵐ[P] Y := by
  have hall : ∀ᵐ a ∂P, ∀ t : ℚ, (t : ℝ) < X a → (t : ℝ) < Y a := by
    refine ae_all_iff.mpr fun t ↦ ?_
    by_contra! hf
    obtain ⟨a,⟨ha,ha'⟩,hc'⟩ := (hf.and_eventually hc).exists
    have h : Y ⁻¹' Ioi (t : ℝ) ≤ᵐ[P] X ⁻¹' Ioi (t : ℝ) := by
      filter_upwards [hc'] with b hb
      intro hy
      exact lt_of_not_ge fun hx ↦ (hb (hx.trans_lt ha)).not_gt (ha'.trans_lt hy)
    specialize hl t
    rw [Measure.map_apply_of_aemeasurable hX measurableSet_Ioi,
      Measure.map_apply_of_aemeasurable hY measurableSet_Ioi] at hl
    have e := ae_eq_of_ae_subset_of_measure_ge h hl
      (hY.nullMeasurableSet_preimage measurableSet_Ioi) (measure_ne_top _ _)
    obtain ⟨b,⟨hb,hb'⟩,hy⟩ := (hf.and_eventually e.symm.le).exists
    exact hb'.not_gt (hy hb)
  filter_upwards [hall] with a ha
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn h
  exact ht.not_gt (ha t ht')

end

variable {m r : ℝ} {X : ℝ → ℝ} {s : Set ℝ}

lemma quantile_rep (hm : 0 ≤ m) (hX : AEMeasurable X (rankMeasure m))
    (hs : ∀ᵐ a ∂rankMeasure m, a ∈ s) (ho : MonotoneOn X s) :
    quantile ((rankMeasure m).map X) =ᵐ[rankMeasure m] X := by
  let μ := (rankMeasure m).map X
  have he : μ.real univ = m := (real_map_univ hX).trans (real_rankMeasure_univ hm)
  have hl : (rankMeasure m).map (quantile μ) = μ := by
    simpa only [he] using quantile_map μ
  have hq : MonotoneOn (quantile μ) (Ioo 0 m) := by simpa only [he] using quantile_monotoneOn μ
  apply EventuallyLE.antisymm
  · refine ae_le_of_coupled (measurable_quantile μ).aemeasurable hX ?_ (fun t ↦ by rw [hl])
    filter_upwards [ae_rankMeasure m,hs] with a ha ha'
    filter_upwards [ae_rankMeasure m,hs] with b hb hb'
    intro h
    exact ho hb' ha' (lt_of_not_ge fun h' ↦ h.not_ge (hq ha hb h')).le
  · refine ae_le_of_coupled hX (measurable_quantile μ).aemeasurable ?_ (fun t ↦ by rw [hl])
    filter_upwards [ae_rankMeasure m,hs] with a ha ha'
    filter_upwards [ae_rankMeasure m,hs] with b hb hb'
    intro h
    exact hq hb ha (lt_of_not_ge fun h' ↦ h.not_ge (ho ha' hb' h')).le

lemma qdown_rep (hm : 0 ≤ m) (hX : AEMeasurable X (rankMeasure m))
    (hs : ∀ᵐ a ∂rankMeasure m, a ∈ s) (ho : AntitoneOn X s) :
    qdown ((rankMeasure m).map X) =ᵐ[rankMeasure m] X := by
  filter_upwards [quantile_rep hm hX.neg hs ho.neg] with r hr
  rw [qdown, AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX]
  exact neg_eq_iff_eq_neg.mpr hr

lemma frequently_left_of_ae_rankMeasure {p : ℝ → Prop}
    (hp : ∀ᵐ a ∂rankMeasure m, p a) (hr : r ∈ Ioo 0 m) : ∃ᶠ a in 𝓝[<] r, p a := by
  intro h
  obtain ⟨l,hl,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  have hf : ∃ᵐ a : ℝ ∂volume, a ∈ Ioo (max 0 l) r :=
    frequently_ae_iff.mpr (by
      change volume (Ioo _ _) ≠ 0
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hr.1 hl))).ne')
  obtain ⟨a,⟨ha,ha'⟩,hp'⟩ := (hf.and_eventually ((ae_restrict_iff' measurableSet_Ioo).mp hp)).exists
  rw [max_lt_iff] at ha
  exact hsub ⟨ha.2,ha'⟩ (hp' ⟨ha.1,ha'.trans hr.2⟩)

lemma quantile_of_left (hX : AEMeasurable X (rankMeasure m))
    (ho : MonotoneOn X (Ioo 0 m)) (hr : r ∈ Ioo 0 m) {x : ℝ} (hx : Tendsto X (𝓝[<] r) (𝓝 x)) :
    quantile ((rankMeasure m).map X) r = x := by
  have hm : 0 ≤ m := (hr.1.trans hr.2).le
  refine tendsto_nhds_unique_of_frequently_eq (quantile_left _ ?_) hx
    (frequently_left_of_ae_rankMeasure (quantile_rep hm hX (ae_rankMeasure m) ho) hr)
  rwa [real_map_univ hX, real_rankMeasure_univ hm]

lemma quantile_map_of_cts {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Monotone f) (hc : ContinuousAt f (quantile μ r)) (hr : r ∈ Ioo 0 (μ.real univ)) :
    quantile (μ.map f) r = f (quantile μ r) := by
  have he : (rankMeasure (μ.real univ)).map (f ∘ quantile μ) = μ.map f := by
    rw [← Measure.map_map hf.measurable (measurable_quantile μ), quantile_map]
  rw [← he]
  exact quantile_of_left (hf.measurable.comp (measurable_quantile μ)).aemeasurable
    (fun _ hx _ hy h ↦ hf (quantile_monotoneOn μ hx hy h)) hr
    (hc.tendsto.comp (quantile_left μ hr))

lemma qdown_of_left (hX : AEMeasurable X (rankMeasure m))
    (ho : AntitoneOn X (Ioo 0 m)) (hr : r ∈ Ioo 0 m) {x : ℝ} (hx : Tendsto X (𝓝[<] r) (𝓝 x)) :
    qdown ((rankMeasure m).map X) r = x := by
  have hm : 0 ≤ m := (hr.1.trans hr.2).le
  refine tendsto_nhds_unique_of_frequently_eq (qdown_left _ ?_) hx
    (frequently_left_of_ae_rankMeasure (qdown_rep hm hX (ae_rankMeasure m) ho) hr)
  rwa [real_map_univ hX, real_rankMeasure_univ hm]

lemma qdown_map_of_cts {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Monotone f) (hc : ContinuousAt f (qdown μ r)) (hr : r ∈ Ioo 0 (μ.real univ)) :
    qdown (μ.map f) r = f (qdown μ r) := by
  have he : (rankMeasure (μ.real univ)).map (f ∘ qdown μ) = μ.map f := by
    rw [← Measure.map_map hf.measurable (measurable_qdown μ), qdown_map]
  rw [← he]
  exact qdown_of_left (hf.measurable.comp (measurable_qdown μ)).aemeasurable
    (fun _ hx _ hy h ↦ hf (qdown_antitoneOn μ hx hy h)) hr
    (hc.tendsto.comp (qdown_left μ hr))

lemma volume_rev (m : ℝ) : MeasurePreserving (m - ·) volume volume := by
  have : (volume : Measure ℝ).IsNegInvariant :=
    ⟨by simpa [Measure.neg] using Real.map_volume_mul_left (a := -1) (by simp)⟩
  exact volume.measurePreserving_sub_left m

lemma rankMeasure_rev (m : ℝ) :
    MeasurePreserving (m - ·) (rankMeasure m) (rankMeasure m) := by
  have e : (m - ·) ⁻¹' Ioo 0 m = Ioo 0 m := by ext; simp
  simpa only [e] using (volume_rev m).restrict_preimage
    (measurableSet_Ioo (a := 0) (b := m))

lemma rev_mem_rank_iff {m x : ℝ} : m - x ∈ Ioo 0 m ↔ x ∈ Ioo 0 m := by
  simp [and_comm]

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

lemma qdown_ae_quantile_rev :
    qdown μ =ᵐ[volume] (fun r ↦ quantile μ (μ.real univ - r)) := by
  have mp := (quantile_mp μ).comp (rankMeasure_rev _)
  have h := qdown_rep measureReal_nonneg mp.measurable.aemeasurable (ae_rankMeasure _)
    (fun _ hx _ hy h ↦ quantile_monotoneOn μ (rev_mem_rank_iff.mpr hy)
      (rev_mem_rank_iff.mpr hx) (by linarith))
  rw [mp.map_eq] at h
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h] with r hr
  by_cases hr' : r ∈ Ioo 0 (μ.real univ)
  · exact hr hr'
  · exact (qdown_of_notMem hr').trans
      (quantile_of_notMem ((not_congr rev_mem_rank_iff).mpr hr')).symm

lemma quantile_ae_qdown_rev :
    quantile μ =ᵐ[volume] (fun r ↦ qdown μ (μ.real univ - r)) := by
  filter_upwards [(volume_rev (μ.real univ)).quasiMeasurePreserving.ae (qdown_ae_quantile_rev μ)]
    with r hr
  simpa using hr.symm

end OAI.Probability.Langlands
