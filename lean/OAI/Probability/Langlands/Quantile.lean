module

public import OAI.MeasureTheory.Langlands.Tail
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Quantiles

For finite real measures, increasing `quantile μ` and decreasing `qdown μ`.
Left-continuous generalized inverses on the rank interval; push forward `rankMeasure` to μ.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OAI.Probability.Langlands

open MeasureTheory.Langlands

/-- Lebesgue on the rank interval. -/
abbrev rankMeasure (m : ℝ) : Measure ℝ := volume.restrict (Ioo 0 m)

lemma ae_rankMeasure (m : ℝ) : ∀ᵐ r ∂rankMeasure m, r ∈ Ioo 0 m :=
  ae_restrict_mem measurableSet_Ioo

lemma real_map_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : α → β} (hf : AEMeasurable f μ) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hf hs]; rfl

lemma real_map_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : α → β} (hf : AEMeasurable f μ) :
    (μ.map f).real univ = μ.real univ := real_map_apply hf MeasurableSet.univ

variable {m r t : ℝ} {μ : Measure ℝ}

lemma real_rankMeasure_univ (hm : 0 ≤ m) : (rankMeasure m).real univ = m := by
  rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Ioo,
    sub_zero, max_eq_left hm]

lemma real_rankMeasure_Iio (hr : r ∈ Icc 0 m) : (rankMeasure m).real (Iio r) = r := by
  have he : Iio r ∩ Ioo 0 m = Ioo 0 r := Set.ext fun _ ↦
    ⟨fun h ↦ ⟨h.2.1,h.1⟩, fun h ↦ ⟨h.2,h.1,h.2.trans_le hr.2⟩⟩
  rw [measureReal_restrict_apply measurableSet_Iio, he, Real.volume_real_Ioo,
    sub_zero, max_eq_left hr.1]

lemma real_rankMeasure_Iic (hr : r ∈ Icc 0 m) : (rankMeasure m).real (Iic r) = r := by
  rw [← measureReal_congr Iio_ae_eq_Iic, real_rankMeasure_Iio hr]

lemma real_map_neg_univ (μ : Measure ℝ) : (μ.map Neg.neg).real univ = μ.real univ :=
  real_map_univ measurable_neg.aemeasurable

lemma real_map_neg_Iic (μ : Measure ℝ) (t : ℝ) :
    (μ.map Neg.neg).real (Iic (-t)) = μ.real (Ici t) := by
  rw [real_map_apply measurable_neg.aemeasurable measurableSet_Iic]
  congr 1
  ext
  simp

lemma quantile_of_notMem (hr : r ∉ Ioo 0 (μ.real univ)) : quantile μ r = 0 := by
  rw [quantile, ite_eq_right hr]

lemma qdown_of_notMem (hr : r ∉ Ioo 0 (μ.real univ)) : qdown μ r = 0 := by
  rw [qdown, quantile_of_notMem, neg_zero]
  rwa [real_map_neg_univ]

variable [IsFiniteMeasure μ]

lemma quantile_le_iff (hr : r ∈ Ioo 0 (μ.real univ)) :
    quantile μ r ≤ t ↔ r ≤ μ.real (Iic t) := by
  rw [quantile, ite_eq_left hr]
  let s := {t | r ≤ μ.real (Iic t)}
  constructor
  · intro h
    have sne : s.Nonempty := by
      obtain ⟨x,hx⟩ := ((tendsto_real_Iic_atTop μ).eventually (eventually_gt_nhds hr.2)).exists
      exact ⟨x,hx.le⟩
    refine ge_of_tendsto (tendsto_real_Iic_right μ t) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨y, hy : r ≤ _, hyx⟩ := exists_lt_of_csInf_lt sne (h.trans_lt hx)
    exact hy.trans (monotone_real_Iic μ hyx.le)
  · intro h
    obtain ⟨x,hx⟩ := ((tendsto_real_Iic_atBot μ).eventually (eventually_lt_nhds hr.1)).exists
    exact csInf_le (show BddBelow s from ⟨x,fun y hy ↦
      (monotone_real_Iic μ).reflect_lt (hx.trans_le hy) |>.le⟩) h

lemma le_qdown_iff (hr : r ∈ Ioo 0 (μ.real univ)) :
    t ≤ qdown μ r ↔ r ≤ μ.real (Ici t) := by
  rw [qdown, ← neg_le_neg_iff, neg_neg, quantile_le_iff, real_map_neg_Iic]
  rwa [real_map_neg_univ]

lemma lt_quantile_iff (hr : r ∈ Ioo 0 (μ.real univ)) :
    t < quantile μ r ↔ μ.real (Iic t) < r :=
  not_le.symm.trans ((quantile_le_iff hr).not.trans not_le)

lemma qdown_lt_iff (hr : r ∈ Ioo 0 (μ.real univ)) :
    qdown μ r < t ↔ μ.real (Ici t) < r :=
  not_le.symm.trans ((le_qdown_iff hr).not.trans not_le)

lemma quantile_rank (hr : r ∈ Ioo 0 (μ.real univ)) :
    r ∈ Icc (μ.real (Iio (quantile μ r))) (μ.real (Iic (quantile μ r))) := by
  refine ⟨le_of_tendsto (tendsto_real_Iic_left μ _) ?_, (quantile_le_iff hr).mp le_rfl⟩
  filter_upwards [self_mem_nhdsWithin] with x hx using ((lt_quantile_iff hr).mp hx).le

lemma qdown_rank (hr : r ∈ Ioo 0 (μ.real univ)) :
    r ∈ Icc (μ.real (Ioi (qdown μ r))) (μ.real (Ici (qdown μ r))) := by
  refine ⟨le_of_tendsto (tendsto_real_Ici_right μ _) ?_, (le_qdown_iff hr).mp le_rfl⟩
  filter_upwards [self_mem_nhdsWithin] with x hx using ((qdown_lt_iff hr).mp hx).le

variable (μ)

lemma quantile_monotoneOn : MonotoneOn (quantile μ) (Ioo 0 (μ.real univ)) :=
  fun _ hr _ hs h ↦ (quantile_le_iff hr).mpr (h.trans (quantile_rank hs).2)

lemma qdown_antitoneOn : AntitoneOn (qdown μ) (Ioo 0 (μ.real univ)) :=
  fun _ hr _ hs h ↦ (le_qdown_iff hr).mpr (h.trans (qdown_rank hs).2)

lemma quantile_left (hr : r ∈ Ioo 0 (μ.real univ)) :
    Tendsto (quantile μ) (𝓝[<] r) (𝓝 (quantile μ r)) := by
  refine tendsto_order.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hr.1, Ioo_mem_nhdsLT ((lt_quantile_iff hr).mp hx)] with s hs hs'
    exact (lt_quantile_iff ⟨hs.1,hs.2.trans hr.2⟩).mpr hs'.1
  · filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
    exact (quantile_monotoneOn μ ⟨hs.1,hs.2.trans hr.2⟩ hr hs.2.le).trans_lt hx

lemma qdown_left (hr : r ∈ Ioo 0 (μ.real univ)) :
    Tendsto (qdown μ) (𝓝[<] r) (𝓝 (qdown μ r)) :=
  (quantile_left (μ.map Neg.neg) (by rwa [real_map_neg_univ])).neg

@[fun_prop] lemma measurable_quantile : Measurable (quantile μ) := by
  have mono : Monotone ((Ioo 0 (μ.real univ)).domRestrict (quantile μ)) :=
    fun x y h ↦ quantile_monotoneOn μ x.prop y.prop h
  refine measurable_of_restrict_of_restrict_compl measurableSet_Ioo
    mono.measurable ?_
  have e : ((Ioo 0 (μ.real univ))ᶜ).domRestrict (quantile μ) = fun _ ↦ 0 := by
    ext r; exact quantile_of_notMem r.prop
  rw [e]
  exact measurable_const

@[fun_prop] lemma measurable_qdown : Measurable (qdown μ) :=
  (measurable_quantile _).neg

lemma quantile_map :
    (rankMeasure (μ.real univ)).map (quantile μ) = μ := by
  apply measure_ext_of_real_Iic
  intro t
  rw [real_map_apply (measurable_quantile μ).aemeasurable measurableSet_Iic]
  refine Eq.trans (measureReal_congr ?_) (real_rankMeasure_Iic
    ⟨measureReal_nonneg,measureReal_mono (subset_univ _)⟩)
  filter_upwards [ae_rankMeasure (μ.real univ)] with r hr
  exact propext (quantile_le_iff hr)

lemma qdown_map :
    (rankMeasure (μ.real univ)).map (qdown μ) = μ := by
  apply measure_ext_of_real_Ici
  intro t
  rw [real_map_apply (measurable_qdown μ).aemeasurable measurableSet_Ici]
  refine Eq.trans (measureReal_congr ?_) (real_rankMeasure_Iic
    ⟨measureReal_nonneg,measureReal_mono (subset_univ _)⟩)
  filter_upwards [ae_rankMeasure (μ.real univ)] with r hr
  exact propext (le_qdown_iff hr)

lemma quantile_mp : MeasurePreserving (quantile μ) (rankMeasure (μ.real univ)) μ :=
  ⟨measurable_quantile μ, quantile_map μ⟩

lemma qdown_mp : MeasurePreserving (qdown μ) (rankMeasure (μ.real univ)) μ :=
  ⟨measurable_qdown μ, qdown_map μ⟩

omit [IsFiniteMeasure μ] in
lemma indicator_quantile : (Ioo 0 (μ.real univ)).indicator (quantile μ) = quantile μ :=
  indicator_eq_self.mpr fun _ hr ↦ not_not.mp fun h ↦ hr (quantile_of_notMem h)

lemma integral_quantile_comp {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) :
    (∫ r in Ioo 0 (μ.real univ), f (quantile μ r)) = ∫ x, f x ∂μ := by
  rw [← integral_map (measurable_quantile μ).aemeasurable, quantile_map]
  rwa [quantile_map]

lemma integral_quantile : (∫ r, quantile μ r) = ∫ x, x ∂μ := by
  rw [← indicator_quantile, integral_indicator measurableSet_Ioo]
  exact integral_quantile_comp μ (f := id) (by fun_prop)

lemma eLpNorm_quantile (p : ℝ≥0∞) : eLpNorm (quantile μ) p volume = eLpNorm id p μ := by
  rw [← indicator_quantile, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo]
  exact eLpNorm_comp_measurePreserving (g := id) (by fun_prop) (quantile_mp μ)

lemma memLp_quantile {p : ℝ≥0∞} : MemLp (quantile μ) p volume ↔ MemLp id p μ := by
  rw [MemLp,MemLp,eLpNorm_quantile]

lemma integrable_quantile : Integrable (quantile μ) ↔ Integrable id μ := by
  rw [← memLp_one_iff_integrable, memLp_quantile, memLp_one_iff_integrable]

omit [IsFiniteMeasure μ] in
lemma indicator_qdown : (Ioo 0 (μ.real univ)).indicator (qdown μ) = qdown μ :=
  indicator_eq_self.mpr fun _ hr ↦ not_not.mp fun h ↦ hr (qdown_of_notMem h)

lemma integral_qdown_comp {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) :
    (∫ r in Ioo 0 (μ.real univ), f (qdown μ r)) = ∫ x, f x ∂μ := by
  rw [← integral_map (measurable_qdown μ).aemeasurable, qdown_map]
  rwa [qdown_map]

lemma integral_qdown : (∫ r, qdown μ r) = ∫ x, x ∂μ := by
  rw [← indicator_qdown, integral_indicator measurableSet_Ioo]
  exact integral_qdown_comp μ (f := id) (by fun_prop)

lemma eLpNorm_qdown (p : ℝ≥0∞) : eLpNorm (qdown μ) p volume = eLpNorm id p μ := by
  rw [← indicator_qdown, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo]
  exact eLpNorm_comp_measurePreserving (g := id) (by fun_prop) (qdown_mp μ)

lemma memLp_qdown {p : ℝ≥0∞} : MemLp (qdown μ) p volume ↔ MemLp id p μ := by
  rw [MemLp,MemLp,eLpNorm_qdown]

lemma integrable_qdown : Integrable (qdown μ) ↔ Integrable id μ := by
  rw [← memLp_one_iff_integrable, memLp_qdown, memLp_one_iff_integrable]

end OAI.Probability.Langlands
