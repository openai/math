module

public import OAI.Probability.Langlands.Quantile
public import OAI.Probability.Langlands.Call
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Lorenz curve

Duality between calls and integrated upper (descending) quantiles.
-/

public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace OAI.Probability.Langlands

open MeasureTheory.Langlands

variable {μ ν : Measure ℝ} {r s t x : ℝ}

lemma lorenz_nonpos (μ : Measure ℝ) (hr : r ≤ 0) : lorenz μ r = 0 := by
  rw [lorenz, Ioo_eq_empty_of_le hr, setIntegral_empty]

@[simp] lemma lorenz_zero (μ : Measure ℝ) : lorenz μ 0 = 0 :=
  lorenz_nonpos μ le_rfl

variable [IsFiniteMeasure μ]

lemma lorenz_above (hr : μ.real univ ≤ r) : lorenz μ r = ∫ x, x ∂μ := by
  rw [lorenz, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_qdown]
  intro s hs
  exact qdown_of_notMem (fun h ↦ hs ⟨h.1,h.2.trans_le hr⟩)

lemma lorenz_mass (μ : Measure ℝ) [IsFiniteMeasure μ] :
    lorenz μ (μ.real univ) = ∫ x, x ∂μ :=
  lorenz_above le_rfl

omit [IsFiniteMeasure μ] in
lemma lorenz_as_integral (μ : Measure ℝ) (r : ℝ) :
    lorenz μ r = ∫ s in Iic r, qdown μ s ∂(rankMeasure (μ.real univ)) := by
  rw [lorenz, ← setIntegral_congr_set Iio_ae_eq_Iic, rankMeasure,
    Measure.restrict_restrict measurableSet_Iio]
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator
    (measurableSet_Iio.inter measurableSet_Ioo)]
  congr 1
  ext s
  by_cases hs : s ∈ Ioo 0 (μ.real univ)
  · by_cases hr : s < r
    · rw [indicator_of_mem (show s ∈ Ioo 0 r from ⟨hs.1,hr⟩),
        indicator_of_mem (show s ∈ _ ∩ _ from ⟨hr,hs⟩)]
    · rw [indicator_of_notMem (show s ∉ Ioo 0 r from fun h ↦ hr h.2),
        indicator_of_notMem (show s ∉ Iio r ∩ Ioo 0 (μ.real univ) from fun h ↦ hr h.1)]
  · simp [indicator, qdown_of_notMem hs]

private lemma lorenz_gap (hμ : Integrable id μ) (hr : r ∈ Icc 0 (μ.real univ)) (t : ℝ) :
    callPayoff μ t + r*t - lorenz μ r =
      ∫ s, max (qdown μ s - t) 0 - (Iic r).indicator (fun u ↦ qdown μ u - t) s
        ∂(rankMeasure (μ.real univ)) := by
  have i : Integrable (qdown μ) (rankMeasure (μ.real univ)) :=
    ((integrable_qdown μ).mpr hμ).restrict
  rw [integral_sub, integral_indicator measurableSet_Iic,
    integral_sub i.restrict (integrable_const t),
    setIntegral_const, real_rankMeasure_Iic hr, smul_eq_mul, ← lorenz_as_integral,
    integral_qdown_comp μ (f := fun x ↦ max (x-t) 0) (by fun_prop)]
  · unfold callPayoff
    ring
  · exact (i.sub (integrable_const t)).sup (integrable_const _)
  · exact (i.sub (integrable_const t)).indicator measurableSet_Iic

lemma lorenz_le_call (hμ : Integrable id μ) (hr : r ∈ Icc 0 (μ.real univ)) (t : ℝ) :
    lorenz μ r ≤ callPayoff μ t + r*t := by
  rw [← sub_nonneg, lorenz_gap hμ hr]
  apply integral_nonneg
  intro s
  rw [Pi.zero_apply, sub_nonneg]
  by_cases hs : s ∈ Iic r
  · rw [indicator_of_mem hs]; exact le_max_left _ _
  · rw [indicator_of_notMem hs]; exact le_max_right _ _

lemma lorenz_contact (hμ : Integrable id μ)
    (hr : r ∈ Icc (μ.real (Ioi t)) (μ.real (Ici t))) :
    lorenz μ r = callPayoff μ t + r*t := by
  symm
  have hr' : r ∈ Icc 0 (μ.real univ) :=
    ⟨measureReal_nonneg.trans hr.1, hr.2.trans (measureReal_mono (subset_univ _))⟩
  rw [← sub_eq_zero, lorenz_gap hμ hr']
  apply integral_eq_zero_of_ae
  filter_upwards [ae_rankMeasure (μ.real univ)] with s hs
  rw [Pi.zero_apply, sub_eq_zero]
  by_cases hsr : s ∈ Iic r
  · rw [indicator_of_mem hsr, max_eq_left]
    exact sub_nonneg.mpr ((le_qdown_iff hs).mpr ((mem_Iic.mp hsr).trans hr.2))
  · rw [indicator_of_notMem hsr, max_eq_right]
    exact sub_nonpos.mpr (le_of_not_gt (fun h ↦ hsr (((qdown_rank hs).2.trans
      (measureReal_mono (Ici_subset_Ioi.mpr h))).trans hr.1)))

lemma lorenz_qdown (hμ : Integrable id μ) (hr : r ∈ Ioo 0 (μ.real univ)) :
    lorenz μ r = callPayoff μ (qdown μ r) + r*qdown μ r :=
  lorenz_contact hμ (qdown_rank hr)

lemma le_lorenz_iff (hμ : Integrable id μ) (hr : r ∈ Icc 0 (μ.real univ)) :
    x ≤ lorenz μ r ↔ ∀ t, x ≤ callPayoff μ t + r*t := by
  refine ⟨fun h t ↦ h.trans (lorenz_le_call hμ hr _), fun h ↦ ?_⟩
  rcases hr.1.eq_or_lt with hr₀|hr₀
  · subst r
    rw [lorenz_zero]
    exact ge_of_tendsto' (tendsto_callPayoff_atTop hμ) (by simpa using h)
  rcases hr.2.eq_or_lt with rfl|hr₁
  · rw [lorenz_mass]
    exact ge_of_tendsto' (tendsto_callPayoff_add_atBot hμ) h
  rw [lorenz_qdown hμ ⟨hr₀, hr₁⟩]
  exact h _

lemma call_le_iff (hμ : Integrable id μ) :
    callPayoff μ t ≤ x ↔ ∀ r ∈ Icc 0 (μ.real univ), lorenz μ r ≤ x+r*t := by
  refine ⟨fun h r hr ↦ (lorenz_le_call hμ hr t).trans (by gcongr), fun h ↦ ?_⟩
  specialize h (μ.real (Ioi t)) ⟨measureReal_nonneg,measureReal_mono (subset_univ _)⟩
  rwa [lorenz_contact hμ ⟨le_rfl,measureReal_mono Ioi_subset_Ici_self⟩,
    add_le_add_iff_right] at h

variable [IsFiniteMeasure ν]

lemma call_le_iff_lorenz (hμ : Integrable id μ) (hν : Integrable id ν)
    (hm : μ.real univ = ν.real univ) :
    (∀ t, callPayoff μ t ≤ callPayoff ν t) ↔
      ∀ r ∈ Icc 0 (μ.real univ), lorenz μ r ≤ lorenz ν r := by
  simp_rw [call_le_iff hμ]
  constructor
  · intro h r hr
    exact (le_lorenz_iff hν (hm ▸ hr)).mpr fun t ↦ h t r hr
  · intro h t r hr
    exact (h r hr).trans (lorenz_le_call hν (hm ▸ hr) t)

lemma call_triangle_iff {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hμ : Integrable id μ) (hν : Integrable id ν) (hρ : Integrable id ρ)
    (hm : μ.real univ = ν.real univ) (hm' : μ.real univ = ρ.real univ) :
    (∀ s t, callPayoff μ (s+t) ≤ callPayoff ν s + callPayoff ρ t) ↔
      ∀ r ∈ Icc 0 (μ.real univ), lorenz μ r ≤ lorenz ν r + lorenz ρ r := by
  simp_rw [call_le_iff hμ]
  constructor
  · intro h r hr
    rw [← sub_le_iff_le_add, le_lorenz_iff hν (hm ▸ hr)]
    intro s
    rw [sub_le_comm, le_lorenz_iff hρ (hm' ▸ hr)]
    intro t
    linarith [h s t r hr]
  · intro h s t r hr
    linarith [h r hr, lorenz_le_call hν (hm ▸ hr) s, lorenz_le_call hρ (hm' ▸ hr) t]

lemma lorenz_contact_iff (hμ : Integrable id μ) (hr : r ∈ Icc 0 (μ.real univ)) :
    lorenz μ r = callPayoff μ t + r*t ↔
      r ∈ Icc (μ.real (Ioi t)) (μ.real (Ici t)) := by
  refine ⟨fun h ↦ ?_, lorenz_contact hμ⟩
  constructor
  · apply le_of_tendsto (tendsto_real_Ioi_right μ t)
    filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hu)
    linarith [(callSecants_callPayoff hμ hu).2, lorenz_le_call hμ hr u]
  · apply ge_of_tendsto (tendsto_real_Ioi_left μ t)
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hu)
    linarith [(callSecants_callPayoff hμ hu).1, lorenz_le_call hμ hr u]

lemma lorenz_concaveOn (hμ : Integrable id μ) :
    ConcaveOn ℝ (Icc 0 (μ.real univ)) (lorenz μ) := by
  have hc : Convex ℝ (Icc 0 (μ.real univ)) := convex_Icc ..
  refine ⟨hc, ?_⟩
  intro r hr s hs a b ha hb hab
  apply (le_lorenz_iff hμ (hc hr hs ha hb hab)).mpr
  intro t
  simp only [smul_eq_mul]
  linear_combination a * lorenz_le_call hμ hr t + b * lorenz_le_call hμ hs t +
    callPayoff μ t * hab

omit [IsFiniteMeasure μ] in
lemma lorenz_as_interval (μ : Measure ℝ) (r : ℝ) :
    lorenz μ r = ∫ s in (0:ℝ)..r, qdown μ s := by
  rw [intervalIntegral, integral_Ioc_eq_integral_Ioo]
  have h : (∫ s in Ioc r 0, qdown μ s) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact qdown_of_notMem (fun h ↦ h.1.not_ge hs.2)
  rw [h, sub_zero]; rfl

lemma lorenz_continuous (hμ : Integrable id μ) : Continuous (lorenz μ) := by
  rw [funext (lorenz_as_interval μ)]
  exact ((integrable_qdown μ).mpr hμ).continuous_primitive 0

lemma lorenz_slope_le (hμ : Integrable id μ) (hr : r ∈ Ioo 0 (μ.real univ))
    (hs : s ∈ Icc 0 (μ.real univ)) :
    lorenz μ s - lorenz μ r ≤ qdown μ r * (s - r) := by
  linarith [lorenz_le_call hμ hs (qdown μ r), lorenz_qdown hμ hr]

lemma lorenz_left (hμ : Integrable id μ) (hr : r ∈ Ioo 0 (μ.real univ)) :
    HasDerivWithinAt (lorenz μ) (qdown μ r) (Iio r) r := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (qdown_left μ hr) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hs.2)]
    exact lorenz_slope_le hμ hr ⟨hs.1.le,(hs.2.trans hr.2).le⟩
  · filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
    rw [slope_comm,slope_def_field, div_le_iff₀ (sub_pos.mpr hs.2)]
    exact lorenz_slope_le hμ ⟨hs.1,hs.2.trans hr.2⟩ ⟨hr.1.le,hr.2.le⟩

lemma lorenz_reflect (hμ : Integrable id μ) (hr : r ∈ Icc 0 (μ.real univ)) :
    lorenz (μ.map Neg.neg) r = lorenz μ (μ.real univ - r) - ∫ x, x ∂μ := by
  have hm : r ∈ Icc 0 ((μ.map Neg.neg).real univ) := by rwa [real_map_neg_univ]
  have hs : μ.real univ - r ∈ Icc 0 (μ.real univ) :=
    ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
  have hi := integrable_id_map_neg hμ
  apply le_antisymm
  · rw [le_sub_iff_add_le, le_lorenz_iff hμ hs]
    intro t
    linarith [lorenz_le_call hi hm (-t), callPayoff_sub_reflect hμ t]
  · apply (le_lorenz_iff hi hm).mpr
    intro t
    have h := callPayoff_sub_reflect hμ (-t)
    rw [neg_neg] at h
    linarith [lorenz_le_call hμ hs (-t)]

/-- Integrated lower (increasing) quantile. -/
lemma integral_quantile_eq (hμ : Integrable id μ) (hr : r ∈ Icc 0 (μ.real univ)) :
    (∫ s in Ioo 0 r, quantile μ s) = (∫ x, x ∂μ) - lorenz μ (μ.real univ - r) := by
  rw [← neg_sub, ← lorenz_reflect hμ hr]
  unfold lorenz qdown
  rw [Measure.map_map measurable_neg measurable_neg,
    show (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id by ext; simp,
    Measure.map_id, integral_neg, neg_neg]

omit [IsFiniteMeasure ν] in
lemma callPayoff_mono_measure (hμ : Integrable id μ) (hle : ν ≤ μ) (t : ℝ) :
    callPayoff ν t ≤ callPayoff μ t :=
  integral_mono_measure hle (.of_forall fun _ ↦ le_max_right _ _) (integrable_hinge hμ t)

lemma lorenz_mono_measure (hμ : Integrable id μ) (hle : ν ≤ μ)
    (hr : r ∈ Icc 0 (ν.real univ)) :
    lorenz ν r ≤ lorenz μ r :=
  (le_lorenz_iff hμ ⟨hr.1,hr.2.trans (ENNReal.toReal_mono (measure_ne_top _ _) (hle _))⟩).mpr
    fun t ↦ (lorenz_le_call (hμ.mono_measure hle) hr t).trans (by
      gcongr
      exact callPayoff_mono_measure hμ hle t)

lemma integral_le_lorenz (hμ : Integrable id μ) (hle : ν ≤ μ) :
    (∫ x, x ∂ν) ≤ lorenz μ (ν.real univ) := by
  rw [← lorenz_mass]
  exact lorenz_mono_measure hμ hle ⟨measureReal_nonneg,le_rfl⟩

lemma setIntegral_le_lorenz {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {X : α → ℝ} (hX : Integrable X P) (s : Set α) :
    (∫ a in s, X a ∂P) ≤ lorenz (P.map X) (P.real s) := by
  have hi := (integrable_id_map hX.aemeasurable).mpr hX
  have hμ : (P.restrict s).map X ≤ P.map X := by
    refine Measure.le_iff.mpr fun t ht ↦ ?_
    rw [Measure.map_apply_of_aemeasurable hX.restrict.aemeasurable ht,
      Measure.map_apply_of_aemeasurable hX.aemeasurable ht]
    exact Measure.restrict_le_self ..
  have h := integral_le_lorenz hi hμ
  rwa [integral_id_map hX.restrict.aemeasurable, real_map_univ hX.restrict.aemeasurable,
    measureReal_restrict_apply MeasurableSet.univ, univ_inter] at h

lemma exists_submeasure_lorenz (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hr : r ∈ Icc 0 (μ.real univ)) :
    ∃ ν : Measure ℝ, ν ≤ μ ∧ ν.real univ = r ∧ (∫ x, x ∂ν) = lorenz μ r := by
  refine ⟨((rankMeasure (μ.real univ)).restrict (Iic r)).map (qdown μ), ?_, ?_, ?_⟩
  · refine le_trans ?_ (qdown_map μ).le
    exact Measure.map_mono Measure.restrict_le_self (measurable_qdown μ)
  · rw [real_map_univ (measurable_qdown μ).aemeasurable,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, real_rankMeasure_Iic hr]
  · rw [integral_id_map (measurable_qdown μ).aemeasurable, lorenz_as_integral]

end OAI.Probability.Langlands
