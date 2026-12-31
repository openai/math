module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Convolution arguments for comparing translated spectral measures. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

variable {ι : Type*} [Fintype ι]
local notation "E" => ι → ℝ

private theorem slide (g : E → ℝ≥0∞) (hg : Measurable g) (x : E) :
    ∫⁻ l, g (x - l) = ∫⁻ y, g y :=
  (Measure.measurePreserving_sub_left volume x).lintegral_comp hg

private theorem slide_swap (μ : Measure E) [SFinite μ]
    (f g : E → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ l, f l * ∫⁻ x, g (x - l) ∂μ) =
      ∫⁻ x, (∫⁻ l, f l * g (x - l)) ∂μ := by
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr (fun l => ?_)
    exact (lintegral_const_mul _ (hg.comp (measurable_id.sub measurable_const))).symm
  · exact ((hf.comp measurable_snd).mul
      (hg.comp (measurable_fst.sub measurable_snd))).aemeasurable

private theorem slide_upper (μ : Measure E) [SFinite μ]
    (f g v : E → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hv : Measurable v)
    (h : ∀ x l, g (x - l) ≠ 0 → f l ≤ v x) :
    (∫⁻ l, f l * ∫⁻ x, g (x - l) ∂μ) ≤ (∫⁻ x, v x ∂μ) * ∫⁻ y, g y := by
  rw [slide_swap μ f g hf hg, ← lintegral_mul_const _ hv]
  refine lintegral_mono fun x => ?_
  have hm : Measurable (fun l => g (x - l)) := hg.comp (measurable_const.sub measurable_id)
  rw [← slide g hg x, ← lintegral_const_mul _ hm]
  refine lintegral_mono fun l => ?_
  by_cases h0 : g (x - l) = 0
  · simp [h0]
  exact mul_le_mul_left (h x l h0) _

private theorem slide_lower (μ : Measure E) [SFinite μ]
    (f g v : E → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hv : Measurable v)
    (h : ∀ x l, g (x - l) ≠ 0 → f l ≥ v x) :
    (∫⁻ l, f l * ∫⁻ x, g (x - l) ∂μ) ≥ (∫⁻ x, v x ∂μ) * ∫⁻ y, g y := by
  change _ ≤ _
  rw [slide_swap μ f g hf hg, ← lintegral_mul_const _ hv]
  refine lintegral_mono fun x => ?_
  have hm : Measurable (fun l => g (x - l)) := hg.comp (measurable_const.sub measurable_id)
  rw [← slide g hg x, ← lintegral_const_mul _ hm]
  refine lintegral_mono fun l => ?_
  by_cases h0 : g (x - l) = 0
  · simp [h0]
  exact mul_le_mul_left (h x l h0) _

private def lamp (s : Set E) : E → ℝ≥0∞ := s.indicator fun _ => 1
omit [Fintype ι] in
private lemma lamp_m {s : Set E} (hs : MeasurableSet s) : Measurable (lamp s) :=
  measurable_const.indicator hs
omit [Fintype ι] in
private lemma lamp_int (μ : Measure E) {s : Set E} (hs : MeasurableSet s) :
    (∫⁻ x, lamp s x ∂μ) = μ s := by
  simp [lamp, lintegral_indicator hs]
omit [Fintype ι] in
private lemma lamp_le {s t : Set E} {x y : E} (h : x ∈ s → y ∈ t) :
    lamp s x ≤ lamp t y := by
  by_cases hx : x ∈ s
  · simp [lamp, hx, h hx]
  simp [lamp, hx]

/-- Weighted sliding: if every relevant translate of S has μ-mass at least c. -/
theorem slide_mass (μ : Measure E) [SFinite μ]
    (f v : E → ℝ≥0∞) (c : ℝ≥0∞) (s : Set E)
    (hf : Measurable f) (hv : Measurable v) (hs : MeasurableSet s)
    (h : ∀ x l, x - l ∈ s → f l ≤ v x)
    (low : ∀ l, f l ≠ 0 → c ≤ μ {x | x - l ∈ s}) :
    (∫⁻ x, f x) * c ≤ (∫⁻ x, v x ∂μ) * volume s := by
  rw [← lintegral_mul_const _ hf, ← lamp_int volume hs]
  refine le_trans ?_ (slide_upper μ f _ v hf (lamp_m hs) hv ?_)
  · refine lintegral_mono fun l => ?_
    by_cases hl : f l = 0
    · simp [hl]
    refine mul_le_mul_right (le_trans (low l hl) ?_) _
    have hm : MeasurableSet {x | x - l ∈ s} := hs.preimage (measurable_id'.sub measurable_const)
    rw [← lamp_int μ hm]
    exact lintegral_mono fun _ => lamp_le fun ht => ht
  · intro x l hx
    apply h
    by_contra hn
    simp [lamp, hn] at hx

/-- Continuous coordinate-cube tent. -/
def tent (r : ℝ) (x : E) : ℝ := max 0 (r - ‖x‖)

theorem tent_nonneg (r : ℝ) (x : E) : 0 ≤ tent r x := le_max_left ..

theorem tent_continuous (r : ℝ) : Continuous (tent r : E → ℝ) :=
  continuous_const.max (continuous_const.sub continuous_norm)

theorem tent_pos {r : ℝ} {x : E} : 0 < tent r x ↔ ‖x‖ < r := by
  simp [tent]

theorem tent_integrable (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (r : ℝ) (a : E) :
    Integrable (fun x => tent r (x - a)) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (tent_continuous r).comp (continuous_id.sub continuous_const)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a r)
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (tent_pos.mp (lt_of_le_of_ne (tent_nonneg ..) (Ne.symm hx))).le

theorem le_of_tent (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (test : ∀ (r : ℝ), 0 < r → ∀ a,
      (∫ x, tent r (x - a) ∂μ) ≤ ∫ x, tent r (x - a) ∂ν) :
    μ ≤ ν := by
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [s.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU => ?_
  refine le_trans (measure_mono hs) ?_
  rw [hU.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hKC => ?_
  obtain ⟨δ, δp, hδ⟩ := hKC.exists_thickening_subset_open hU hK
  let r := δ/2
  have rp : 0 < r := half_pos δp
  let W := Metric.thickening r K
  have hW : MeasurableSet W := Metric.isOpen_thickening.measurableSet
  have hWU : Metric.thickening r W ⊆ U := by
    apply (Metric.thickening_thickening_subset r r K).trans
    simpa [r] using hδ
  let g (x : E) := ENNReal.ofReal (tent r x)
  have hg : Measurable g := (tent_continuous r).measurable.ennreal_ofReal
  have hg0 (x l : E) (h : g (x-l) ≠ 0) : dist x l < r := by
    simpa [g, ENNReal.ofReal_eq_zero, tent_pos, dist_eq_norm] using h
  have change_int (m : Measure E) [IsFiniteMeasureOnCompacts m] (l : E) :
      (∫⁻ x, g (x - l) ∂m) = ENNReal.ofReal (∫ x, tent r (x-l) ∂m) :=
    (ofReal_integral_eq_lintegral_ofReal (tent_integrable m r l)
      (Filter.Eventually.of_forall fun _ => tent_nonneg ..)).symm
  have pos : 0 < ∫ x : E, tent r x := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 0)
      (tent_continuous r) ?_ (tent_nonneg r) ?_
    · simpa only [sub_zero] using tent_integrable (volume : Measure E) r 0
    · exact (tent_pos.mpr (by simpa using rp)).ne'
  have cg := change_int volume 0
  simp only [sub_zero] at cg
  apply (ENNReal.mul_le_mul_iff_left (c := ∫⁻ y, g y)
    (by rw [cg]; exact (ENNReal.ofReal_pos.mpr pos).ne')
    (by rw [cg]; exact ENNReal.ofReal_ne_top)).mp
  rw [← lamp_int μ hKC.measurableSet, ← lamp_int ν hU.measurableSet]
  have lo (x l : E) (h : g (x-l) ≠ 0) : lamp K x ≤ lamp W l :=
    lamp_le fun hx => Metric.mem_thickening_iff.mpr
      ⟨x,hx,by rw [dist_comm]; exact hg0 _ _ h⟩
  have hi (x l : E) (h : g (x-l) ≠ 0) : lamp W l ≤ lamp U x :=
    lamp_le fun hl => hWU (Metric.mem_thickening_iff.mpr ⟨l,hl,hg0 _ _ h⟩)
  refine le_trans (slide_lower μ _ _ _ (lamp_m hW) hg
    (lamp_m hKC.measurableSet) lo) ?_
  refine le_trans ?_ (slide_upper ν _ _ _ (lamp_m hW) hg (lamp_m hU.measurableSet) hi)
  refine lintegral_mono fun l => mul_le_mul_right ?_ _
  rw [change_int, change_int]
  exact ENNReal.ofReal_le_ofReal (test r rp l)

theorem translate_of_tent (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (l : E)
    (test : ∀ (r : ℝ), 0 < r → ∀ a,
      (∫ x, tent r (x - a) ∂μ) ≤ ∫ x, tent r (x - l - a) ∂ν)
    {s : Set E} (hs : MeasurableSet s) :
    μ s ≤ ν {x | x - l ∈ s} := by
  have hm : Measurable (fun x => x - l) := measurable_id.sub measurable_const
  have h : μ ≤ ν.map (fun x => x - l) := by
    refine le_of_tent _ _ (fun r rp a => ?_)
    rw [integral_map hm.aemeasurable]
    · exact test r rp a
    · exact ((tent_continuous r).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
  exact (h s).trans_eq (Measure.map_apply hm hs)

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
