module

public import OAI.NumberTheory.Langlands.TimeGroup.Arch
public import OAI.NumberTheory.Langlands.FiniteOffOne
public import OAI.NumberTheory.Langlands.TimeGroup.Marginal
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! Basic properties of the archimedean contact measure. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.TimeGroup

open Langlands

open _root_.MeasureTheory Multiplicative Set
open scoped ENNReal

private lemma aux {t : ℝ} (h : t ≠ 0) : 1 - Real.exp (-t) ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (by rw [← Real.exp_zero]; exact Real.exp_injective.ne (neg_ne_zero.mpr h)))

lemma plusDensity_nonneg (t : ℝ) : 0 ≤ plusDensity t := by
  unfold plusDensity; positivity

lemma plusDensity_pos {t : ℝ} (ht : t ≠ 0) : 0 < plusDensity t :=
  one_div_pos.mpr (mul_pos (by norm_num) (abs_pos.mpr (aux ht)))

lemma minusDensity_pos (t : ℝ) : 0 < minusDensity t := by
  unfold minusDensity; positivity

lemma minusDensity_le (t : ℝ) : minusDensity t ≤ 1/2 := by
  unfold minusDensity
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.exp_pos (-t)]

lemma continuousAt_plusDensity {t : ℝ} (ht : t ≠ 0) : ContinuousAt plusDensity t :=
  continuousAt_const.div (continuousAt_const.mul <|
    (continuousAt_const.sub (continuousAt_id.neg.rexp)).abs)
    (mul_ne_zero (by norm_num) (abs_ne_zero.mpr (aux ht)))

@[fun_prop] lemma measurable_plusDensity : Measurable plusDensity := by
  unfold plusDensity; fun_prop

@[fun_prop] lemma continuous_minusDensity : Continuous minusDensity := by
  unfold minusDensity; fun_prop (disch := intro; positivity)
lemma plusDensity_neg (t : ℝ) :
    plusDensity (-t) = Real.exp (-t) * plusDensity t := by
  have p := Real.exp_pos t
  unfold plusDensity
  rw [neg_neg, Real.exp_neg, ← one_div (Real.exp t), sub_div' p.ne',
    one_mul, abs_div, abs_of_pos p, abs_sub_comm (Real.exp t)]
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc, div_div_eq_mul_div, one_div, one_div, inv_mul_cancel₀ p.ne', one_div]

lemma minusDensity_neg (t : ℝ) :
    minusDensity (-t) = Real.exp (-t) * minusDensity t := by
  unfold minusDensity
  rw [neg_neg, Real.exp_neg]
  field_simp
  ring

lemma plusDensity_positive {t : ℝ} (ht : 0 < t) :
    plusDensity t = 1/(2 * (1 - Real.exp (-t))) := by
  rw [plusDensity, abs_of_pos (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)))]

lemma density_sum {t : ℝ} (ht : 0 < t) :
    plusDensity t + minusDensity t = 1/(1 - Real.exp (-2*t)) := by
  rw [plusDensity_positive ht, minusDensity, show -2*t = -t + -t by ring, Real.exp_add,
    show ∀ r : ℝ, 1 - r*r = (1 - r)*(1+r) from fun _ => by ring]
  have := aux ht.ne'
  field_simp
  ring

lemma plusMeasure_ac : plusMeasure ≪ volume :=
  withDensity_absolutelyContinuous ..

lemma minusMeasure_ac : minusMeasure ≪ volume :=
  withDensity_absolutelyContinuous ..
lemma ac_plusMeasure : volume ≪ plusMeasure := by
  apply withDensity_absolutelyContinuous' (by fun_prop)
  filter_upwards [Measure.ae_ne volume 0] with t ht
  exact (ENNReal.ofReal_pos.mpr (plusDensity_pos ht)).ne'

lemma ac_minusMeasure : volume ≪ minusMeasure :=
  withDensity_absolutelyContinuous' (by fun_prop)
    (ae_of_all _ fun t => (ENNReal.ofReal_pos.mpr (minusDensity_pos t)).ne')

instance : Measure.IsOpenPosMeasure plusMeasure :=
  ac_plusMeasure.isOpenPosMeasure

instance : Measure.IsOpenPosMeasure minusMeasure :=
  ac_minusMeasure.isOpenPosMeasure

instance : NullSingletonClass plusMeasure where
  measure_singleton _ := plusMeasure_ac (measure_singleton _)

instance : NullSingletonClass minusMeasure where
  measure_singleton _ := minusMeasure_ac (measure_singleton _)

instance : SigmaFinite plusMeasure := by unfold plusMeasure; infer_instance

lemma plusMeasure_lt_top {s : Set ℝ} (hs : IsCompact s) (h0 : 0 ∉ s) :
    plusMeasure s < ∞ := by
  rw [plusMeasure, withDensity_apply _ hs.measurableSet]
  have hc : ContinuousOn plusDensity s :=
    fun t ht => (continuousAt_plusDensity (ne_of_mem_of_not_mem ht h0)).continuousWithinAt
  exact (hc.integrableOn_compact hs).integrable.lintegral_lt_top

instance : IsFiniteMeasureOnCompacts minusMeasure where
  lt_top_of_isCompact K hk := by
    rw [minusMeasure, withDensity_apply _ hk.measurableSet]
    exact (continuous_minusDensity.continuousOn.integrableOn_compact hk).integrable.lintegral_lt_top
lemma plus_add_minus_restrict :
    (plusMeasure + minusMeasure).restrict (Ioi 0) = positiveMarginal 0 := by
  rw [plusMeasure, minusMeasure, positiveMarginal_zero,
    ← withDensity_add_left (by fun_prop)]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    withDensity_apply _ (hs.inter measurableSet_Ioi), withDensity_apply _ (hs.inter measurableSet_Ioi)]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) ?_
  intro t ht
  rw [Pi.add_apply, ← ENNReal.ofReal_add (plusDensity_nonneg t) (minusDensity_pos t).le,
    density_sum ht.2, one_div]

section
variable {G : Type*} [MeasurableSpace G]

private lemma mble (c : G) :
    Measurable (fun t : ℝ => (ofAdd t, c)) :=
  preserving_ofAdd.measurable.prodMk measurable_const

variable [One G]

lemma archLambda_apply (c : G) {s : Set (TimeGroup G)} (hs : MeasurableSet s) :
    archLambda c s = plusMeasure {t | (ofAdd t, 1) ∈ s} +
      minusMeasure {t | (ofAdd t, c) ∈ s} := by
  rw [archLambda, Measure.add_apply, Measure.map_apply (mble _) hs,
    Measure.map_apply (mble _) hs]
  rfl

lemma map_fst_archLambda (c : G) :
    (archLambda c).map (fun z => z.1.toAdd) = plusMeasure + minusMeasure := by
  have h : Measurable (fun z : TimeGroup G => z.1.toAdd) := preserving_toAdd.measurable.comp measurable_fst
  rw [archLambda, Measure.map_add _ _ h, Measure.map_map h (mble _), Measure.map_map h (mble _)]
  exact congrArg₂ _ Measure.map_id Measure.map_id
lemma archLambda_ae [MeasurableSingletonClass G] (c : G) :
    ∀ᵐ z ∂(archLambda c), z.2 = 1 ∨ z.2 = c := by
  rw [ae_iff, archLambda_apply]
  · simp
  · exact (((measurableSet_singleton _).union (measurableSet_singleton _)).preimage measurable_snd).compl

lemma archLambda_ae_time (c : G) {P : ℝ → Prop} (hp : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ z ∂(archLambda c), P z.1.toAdd := by
  apply ae_of_ae_map (preserving_toAdd.measurable.comp measurable_fst).aemeasurable
  rw [Function.comp_def, map_fst_archLambda, ae_add_measure_iff]
  exact ⟨plusMeasure_ac.ae_le hp, minusMeasure_ac.ae_le hp⟩

instance (c : G) : NullSingletonClass (archLambda c) where
  measure_singleton z := measure_mono_null
    (show {z} ⊆ {x | ¬ x.1.toAdd ≠ z.1.toAdd} by simp)
    (archLambda_ae_time c (Measure.ae_ne volume _))

variable [TopologicalSpace G] [T2Space G] [BorelSpace G]

omit [One G] [MeasurableSpace G] [BorelSpace G] in
private lemma compact_pre (c : G) {s : Set (TimeGroup G)} (hs : IsCompact s) :
    IsCompact {t | (ofAdd t, c) ∈ s} :=
  (hs.image continuous_fst.toAdd).of_isClosed_subset
    (hs.isClosed.preimage (by fun_prop)) (fun t ht => ⟨_, ht, rfl⟩)
lemma finiteOffOne_archLambda (c : G) : FiniteOffOne (archLambda c) where
  zero := measure_singleton _
  lt_top {s} hs h1 := by
    rw [archLambda_apply c hs.measurableSet]
    exact ENNReal.add_lt_top.mpr
      ⟨plusMeasure_lt_top (compact_pre _ hs) h1, (compact_pre _ hs).measure_lt_top⟩

omit [T2Space G] in
lemma archLambda_pos (c : G) {s : Set (TimeGroup G)} (hs : IsOpen s)
    {z : TimeGroup G} (hz : z ∈ s) (hc : z.2 = 1 ∨ z.2 = c) :
    0 < archLambda c s := by
  have ho (d : G) : IsOpen {t | (ofAdd t, d) ∈ s} := hs.preimage (by fun_prop)
  rw [archLambda_apply _ hs.measurableSet]
  rcases z with ⟨t,g⟩
  rcases hc with rfl|rfl
  · exact lt_of_lt_of_le ((ho _).measure_pos _ ⟨t.toAdd, hz⟩) le_self_add
  · exact lt_of_lt_of_le ((ho _).measure_pos _ ⟨t.toAdd, hz⟩) le_add_self

end

lemma map_archLambda {G H : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [Monoid H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (f : G →ₜ* H) (c : G) :
    (archLambda c).map (map f) = archLambda (f c) := by
  have h : Measurable (map f) := (map f).continuous.measurable
  rw [archLambda, Measure.map_add _ _ h, Measure.map_map h (mble _),
    Measure.map_map h (mble _)]
  simp only [archLambda, Function.comp_def, map_mk, map_one]

lemma inv_le_plusDensity {t : ℝ} (ht : 0 < t) : t⁻¹ ≤ 2 * plusDensity t := by
  rw [plusDensity_positive ht, ← mul_div_assoc, mul_one,
    div_mul_eq_div_div, div_self (by norm_num : (2:ℝ) ≠ 0), ← one_div]
  exact one_div_le_one_div_of_le (by
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)))
      (by linarith [Real.add_one_le_exp (-t)])
lemma plusMeasure_Ioo {b : ℝ} (hb : 0 < b) : plusMeasure (Ioo 0 b) = ∞ := by
  by_contra q
  rw [plusMeasure, withDensity_apply _ measurableSet_Ioo] at q
  have h : Integrable plusDensity (volume.restrict (Ioo 0 b)) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ plusDensity_nonneg)).mpr (lt_top_iff_ne_top.mpr q)⟩
  have k : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le]
    apply (h.const_mul 2).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le)]
    exact inv_le_plusDensity ht.1
  exact ((intervalIntegrable_inv_iff.mp k).resolve_left hb.ne) left_mem_uIcc

end OAI.NumberTheory.Langlands.TimeGroup
