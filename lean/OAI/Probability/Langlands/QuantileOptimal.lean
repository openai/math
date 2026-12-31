module

public import OAI.Probability.Langlands.Quantile
public import OAI.Probability.Langlands.ConvexOrder.ConvexComparison
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Sorted coupling optimality

The increasing quantile coupling minimizes the law of the difference in convex order:
cost for each hinge is minimized by layer cake.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace OAI.Probability.Langlands

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P] {X Y : α → ℝ}

lemma lintegral_sub_layer (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (∫⁻ a, ENNReal.ofReal (X a - Y a) ∂P) = ∫⁻ t, P {a | Y a ≤ t ∧ t < X a} := by
  let f (a : α) (t : ℝ) : ℝ≥0∞ := if Y a ≤ t ∧ t < X a then 1 else 0
  have hf (a : α) : (∫⁻ t, f a t) = ENNReal.ofReal (X a - Y a) := by
    rw [← Real.volume_Ico, ← lintegral_indicator_one measurableSet_Ico]
    congr 1
    ext
    simp [f,indicator]
  simp_rw [← hf]
  rw [lintegral_lintegral_swap]
  · congr 1
    ext t
    change _ = P ({a | Y a ≤ t} ∩ {a | t < X a})
    rw [← lintegral_indicator_one₀ ((nullMeasurableSet_le hY aemeasurable_const).inter
      (nullMeasurableSet_lt aemeasurable_const hX))]
    congr 1
    ext
    simp [f,indicator]
  · have hx := hX.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν := volume (α := ℝ)))
    have hy := hY.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν := volume (α := ℝ)))
    let s := {p : α × ℝ | Y p.1 ≤ p.2 ∧ p.2 < X p.1}
    have e : Function.uncurry f = s.indicator (fun _ ↦ 1) := by
      ext
      simp [Function.uncurry,s,f,indicator]
    rw [e]
    exact aemeasurable_const.indicator₀ ((nullMeasurableSet_le hy measurable_snd.aemeasurable).inter
      (nullMeasurableSet_lt measurable_snd.aemeasurable hx))

lemma quantile_layer (hm : μ.real univ = ν.real univ) (s t : ℝ) :
    rankMeasure (μ.real univ) {r | quantile ν r ≤ s ∧ t < quantile μ r} =
      ν (Iic s) - μ (Iic t) := by
  rw [← ofReal_measureReal (measure_ne_top ν _),
    ← ofReal_measureReal (measure_ne_top μ _), ← ENNReal.ofReal_sub _ measureReal_nonneg,
    ← Real.volume_Ioc]
  calc
    _ = rankMeasure (μ.real univ) (Ioc (μ.real (Iic t)) (ν.real (Iic s))) := by
      apply measure_congr
      filter_upwards [ae_rankMeasure (μ.real univ)] with r hr
      exact propext ((and_congr (quantile_le_iff (μ := ν) (hm ▸ hr)) (lt_quantile_iff hr)).trans and_comm)
    _ = _ := by
      rw [measure_congr Ioo_ae_eq_Ioc.symm, measure_congr Ioo_ae_eq_Ioc.symm,
        Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr]
      exact Ioo_subset_Ioo measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq hm.symm)

lemma ofReal_call_sub (hX : Integrable X P) (hY : Integrable Y P) (s : ℝ) :
    ENNReal.ofReal (callPayoff (P.map (fun a ↦ X a - Y a)) s) =
      ∫⁻ t, P {a | Y a ≤ t-s ∧ t < X a} := by
  have h : Integrable (fun a ↦ max (X a-Y a-s) 0) P :=
    ((hX.sub hY).sub (integrable_const _)).sup (integrable_const _)
  rw [callPayoff_map (X := fun a ↦ X a - Y a) (hX.aemeasurable.sub hY.aemeasurable),
    ofReal_integral_eq_lintegral_ofReal h (.of_forall fun _ ↦ le_max_right _ _)]
  simp_rw [sub_sub, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  rw [lintegral_sub_layer (Y := fun a ↦ Y a+s) hX.aemeasurable (hY.aemeasurable.add aemeasurable_const)]
  simp_rw [le_sub_iff_add_le]

/-- Difference under the comonotone coupling. -/
@[expose] def qdiff (μ ν : Measure ℝ) : Measure ℝ :=
  (rankMeasure (μ.real univ)).map (fun r ↦ quantile μ r - quantile ν r)

instance (μ ν : Measure ℝ) : IsFiniteMeasure (qdiff μ ν) := by
  unfold qdiff; infer_instance

lemma real_qdiff (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (qdiff μ ν).real univ = μ.real univ := by
  rw [qdiff,real_map_univ (by fun_prop),real_rankMeasure_univ measureReal_nonneg]

lemma integrable_qdiff (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable id (qdiff μ ν) :=
  (integrable_id_map (by fun_prop)).mpr
    (((integrable_quantile μ).mpr hμ).sub ((integrable_quantile ν).mpr hν)).restrict

lemma integral_qdiff (hμ : Integrable id μ) (hν : Integrable id ν)
    (hm : μ.real univ = ν.real univ) :
    (∫ x, x ∂(qdiff μ ν)) = (∫ x, x ∂μ) - ∫ x, x ∂ν := by
  rw [qdiff,integral_id_map (by fun_prop), integral_sub ((integrable_quantile μ).mpr hμ).restrict
    (((integrable_quantile ν).mpr hν).restrict), ← integral_quantile μ, ← integral_quantile ν,
    ← integral_indicator measurableSet_Ioo, indicator_quantile, hm,
    ← integral_indicator measurableSet_Ioo, indicator_quantile]

lemma ofReal_call_qdiff (hμ : Integrable id μ) (hν : Integrable id ν)
    (hm : μ.real univ = ν.real univ) (s : ℝ) :
    ENNReal.ofReal (callPayoff (qdiff μ ν) s) =
      ∫⁻ t, ν (Iic (t-s)) - μ (Iic t) := by
  rw [qdiff,ofReal_call_sub ((integrable_quantile μ).mpr hμ).restrict
    (((integrable_quantile ν).mpr hν).restrict)]
  simp only [quantile_layer hm]

lemma quantile_optimal (hX : Integrable X P) (hY : Integrable Y P) :
    ConvexOrder (qdiff (P.map X) (P.map Y)) (P.map fun a ↦ X a - Y a) := by
  have h : Integrable (fun a ↦ X a-Y a) P := hX.sub hY
  have iX := (integrable_id_map hX.aemeasurable).mpr hX
  have iY := (integrable_id_map hY.aemeasurable).mpr hY
  have hm := (real_map_univ hX.aemeasurable).trans (real_map_univ hY.aemeasurable).symm
  refine ⟨inferInstance,inferInstance,integrable_qdiff iX iY,
    (integrable_id_map h.aemeasurable).mpr h, ?_, ?_, ?_⟩
  · rw [real_qdiff, real_map_univ hX.aemeasurable, real_map_univ h.aemeasurable]
  · rw [integral_qdiff iX iY hm, integral_id_map h.aemeasurable,
      integral_id_map hX.aemeasurable, integral_id_map hY.aemeasurable, integral_sub hX hY]
  · intro s
    rw [← ENNReal.ofReal_le_ofReal_iff (callPayoff_nonneg ..), ofReal_call_qdiff iX iY hm,
      ofReal_call_sub hX hY]
    apply lintegral_mono
    intro t
    dsimp only
    rw [Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic, tsub_le_iff_right]
    refine (measure_mono ?_).trans (measure_union_le ..)
    intro a ha
    exact (lt_or_ge t (X a)).imp (fun h ↦ ⟨ha,h⟩) id

lemma eLpNorm_qdiff (hm : μ.real univ = ν.real univ) (p : ℝ≥0∞) :
    eLpNorm id p (qdiff μ ν) =
      eLpNorm (fun r ↦ quantile μ r - quantile ν r) p volume := by
  rw [qdiff, eLpNorm_map_measure (by fun_prop) (by fun_prop),
    ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo, Function.id_comp]
  have he (r) (hr : r ∉ Ioo 0 (μ.real univ)) :
      quantile μ r - quantile ν r = 0 := by
    rw [quantile_of_notMem hr, quantile_of_notMem (μ := ν) (hm ▸ hr), sub_self]
  rw [indicator_eq_self.mpr (fun r hr ↦ by_contra fun h ↦ hr (he r h))]

lemma eLpNorm_quantile_sub_le (hX : Integrable X P) (hY : Integrable Y P)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun r ↦ quantile (P.map X) r - quantile (P.map Y) r) p volume ≤
      eLpNorm (fun a ↦ X a-Y a) p P := by
  rw [← eLpNorm_qdiff ((real_map_univ hX.aemeasurable).trans
    (real_map_univ hY.aemeasurable).symm)]
  have h : AEMeasurable (fun a ↦ X a-Y a) P := hX.aemeasurable.sub hY.aemeasurable
  exact ((quantile_optimal hX hY).eLpNorm_id_le hp).trans_eq
    (eLpNorm_map_measure (by fun_prop) h)

lemma wDist_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hX : MemLp X p P) (hY : MemLp Y p P) :
    wDist p (P.map X) (P.map Y) ≤ lpNorm (fun a ↦ X a - Y a) p P := by
  have h : MemLp (fun a ↦ X a-Y a) p P := hX.sub hY
  rw [wDist, ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono h.ne (eLpNorm_quantile_sub_le
    (hX.integrable hp) (hY.integrable hp) hp)

end OAI.Probability.Langlands
