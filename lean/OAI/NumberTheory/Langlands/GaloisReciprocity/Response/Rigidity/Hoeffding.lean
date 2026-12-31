module

public import OAI.MeasureTheory.Langlands.Tail
public import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Equality for covariance under quadrant domination
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Hoeffding

open MeasureTheory.Langlands

private abbrev Plane := ℝ × ℝ

private def hi (a x : ℝ) : ℝ := if a ≤ x then 1 else 0
private def q (x a : ℝ) := hi a x - hi a 0
private def k (x a : Plane) := q x.1 a.1 * q x.2 a.2

private lemma q_int (x : ℝ) :
    Integrable (q x) ∧ (∫ a, q x a) = x ∧ (∫ a, ‖q x a‖) = ‖x‖ := by
  rcases le_total 0 x with h|h
  · have e : q x = (Ioc 0 x).indicator (fun _ => 1) := by
      ext; simp only [q, hi, indicator_apply, mem_Ioc]; split_ifs <;> grind
    rw [e]
    simp only [integrable_indicator_iff measurableSet_Ioc, norm_indicator_eq_indicator_norm,
      integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le h]
    exact ⟨integrableOn_const (by simp), by simp, by simp [abs_of_nonneg h]⟩
  · have e : q x = (Ioc x 0).indicator (fun _ => -1) := by
      ext; simp only [q, hi, indicator_apply, mem_Ioc]; split_ifs <;> grind
    rw [e]
    simp only [integrable_indicator_iff measurableSet_Ioc, norm_indicator_eq_indicator_norm,
      integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le h]
    exact ⟨integrableOn_const (by simp), by simp, by simp [abs_of_nonpos h]⟩

private lemma k_int (x : Plane) :
    Integrable (k x) ∧ (∫ a, k x a) = x.1 * x.2 ∧ (∫ a, ‖k x a‖) = ‖x.1 * x.2‖ := by
  have volume_eq_prod : (volume : Measure Plane) = volume.prod volume := rfl
  refine ⟨(q_int _).1.mul_prod (q_int _).1, ?_, ?_⟩
  · rw [volume_eq_prod]
    unfold k
    rw [integral_prod_mul, (q_int _).2.1, (q_int _).2.1]
  · simp only [k, norm_mul, volume_eq_prod]
    rw [integral_prod_mul (fun a => ‖q x.1 a‖) (fun a => ‖q x.2 a‖), (q_int _).2.2, (q_int _).2.2]

private def shadow (μ : Measure Plane) (a : Plane) := ∫ x, k x a ∂μ

private lemma shadow_int {μ : Measure Plane} [SFinite μ]
    (h : Integrable (fun x => x.1 * x.2) μ) :
    Integrable (shadow μ) ∧ (∫ a, shadow μ a) = ∫ x, x.1 * x.2 ∂μ := by
  have hm : Measurable (Function.uncurry k) := by
    unfold Function.uncurry k q hi
    refine Measurable.mul (Measurable.sub ?_ ?_) (Measurable.sub ?_ ?_) <;>
      exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
        measurable_const measurable_const
  have hk : Integrable (Function.uncurry k) (μ.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨.of_forall fun x => (k_int x).1, ?_⟩
    simpa only [Function.uncurry, (k_int _).2.2] using h.norm
  refine ⟨hk.integral_prod_right, ?_⟩
  simpa only [shadow, (k_int _).2.1] using (integral_integral_swap hk).symm

private def rect (a : Plane) := Ici a.1 ×ˢ Ici a.2

private lemma shadow_eq (μ : Measure Plane) [IsProbabilityMeasure μ] (a : Plane) :
    shadow μ a = μ.real (rect a) - (μ.map Prod.fst).real (Ici a.1) * hi a.2 0 -
      (μ.map Prod.snd).real (Ici a.2) * hi a.1 0 + hi a.1 0 * hi a.2 0 := by
  let s := (Prod.fst : Plane → ℝ) ⁻¹' Ici a.1
  let t := (Prod.snd : Plane → ℝ) ⁻¹' Ici a.2
  have hs : MeasurableSet s := measurable_fst measurableSet_Ici
  have ht : MeasurableSet t := measurable_snd measurableSet_Ici
  have hr : MeasurableSet (rect a) := measurableSet_Ici.prod measurableSet_Ici
  have e : (fun x => k x a) = fun x =>
      (rect a).indicator (fun _ => (1:ℝ)) x - s.indicator (fun _ => hi a.2 0) x -
      t.indicator (fun _ => hi a.1 0) x + hi a.1 0 * hi a.2 0 := by
    ext x
    unfold k q
    generalize hi a.1 0 = c
    generalize hi a.2 0 = d
    by_cases h : a.1 ≤ x.1 <;> by_cases h' : a.2 ≤ x.2 <;>
      simp [Prod.le_def, hi, s, t, rect, h, h'] <;> ring
  have h1 := (integrable_const (μ := μ) (1:ℝ)).indicator hr
  have h2 := (integrable_const (μ := μ) (hi a.2 0)).indicator hs
  have h3 := (integrable_const (μ := μ) (hi a.1 0)).indicator ht
  rw [shadow, e, integral_add (((h1.sub' h2).sub' h3)) (integrable_const _),
    integral_sub (h1.sub' h2) h3, integral_sub h1 h2, integral_const,
    integral_indicator_const _ hr, integral_indicator_const _ hs,
    integral_indicator_const _ ht, map_measureReal_apply measurable_fst measurableSet_Ici,
    map_measureReal_apply measurable_snd measurableSet_Ici]
  simp [s,t]

private lemma left (μ : Measure Plane) [IsProbabilityMeasure μ] (a : Plane) :
    Tendsto (fun b => μ.real (rect b)) (𝓝[Iio a.1 ×ˢ Iio a.2] a) (𝓝 (μ.real (rect a))) := by
  have hm b : MeasurableSet (rect b) := measurableSet_Ici.prod measurableSet_Ici
  refine tendsto_measureReal_of_mem_iff μ hm (hm _) (.of_forall fun x => ?_)
  change ∀ᶠ b in _, b ≤ x ↔ a ≤ x
  by_cases ha : a ≤ x
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have h : b ≤ a := ⟨le_of_lt hb.1, le_of_lt hb.2⟩
    exact iff_of_true (h.trans ha) ha
  · have : a ∈ (Iic x)ᶜ := ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_Iic.isOpen_compl.mem_nhds this)] with b hb
    exact iff_of_false hb ha

private lemma left_ext {μ ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ᵐ a ∂volume, μ.real (rect a) = ν.real (rect a)) : μ = ν := by
  have he (a : Plane) : μ.real (rect a) = ν.real (rect a) := by
    refine tendsto_nhds_unique_of_frequently_eq (left μ a) (left ν a)
      (frequently_nhdsWithin_iff.mpr (frequently_nhds_iff.mpr fun U ha hU => ?_))
    have hc : a ∈ closure (Iio a.1 ×ˢ Iio a.2) := by
      rw [closure_prod_eq, closure_Iio, closure_Iio]
      exact ⟨le_refl a.1, le_refl a.2⟩
    have ⟨x,hx⟩ := mem_closure_iff.mp hc U hU ha
    have ⟨y,hy⟩ := mem_closure_iff.mp (Measure.dense_of_ae h x)
      (U ∩ (Iio a.1 ×ˢ Iio a.2)) (hU.inter (isOpen_Iio.prod isOpen_Iio)) hx
    exact ⟨y,hy.1.1,hy.2,hy.1.2⟩
  refine Score.measure_ext_Ici_prod fun s t => ?_
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
  exact congrArg _ (he (s,t))

/-- Given equal marginals, upper-quadrant domination integrates to cross-moment
domination; in case of equality, no strict quadrant domination is possible. -/
public theorem ext {μ ν : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : Integrable (fun x => x.1 * x.2) μ) (hn : Integrable (fun x => x.1 * x.2) ν)
    (hf : μ.map Prod.fst = ν.map Prod.fst)
    (hg : μ.map Prod.snd = ν.map Prod.snd)
    (he : ∫ x, x.1 * x.2 ∂μ = ∫ x, x.1 * x.2 ∂ν)
    (h : ∀ᵐ a : ℝ × ℝ ∂volume,
      ν.real (Ici a.1 ×ˢ Ici a.2) ≤ μ.real (Ici a.1 ×ˢ Ici a.2)) : μ = ν := by
  have ⟨hi,hi'⟩ := shadow_int hm
  have ⟨hj,hj'⟩ := shadow_int hn
  have hdiff a : shadow μ a - shadow ν a = μ.real (rect a) - ν.real (rect a) := by
    rw [shadow_eq, shadow_eq, hf, hg]; ring
  have hpos : ∀ᵐ a ∂volume, 0 ≤ shadow μ a - shadow ν a := by
    filter_upwards [h] with a ha
    rwa [hdiff, sub_nonneg]
  have hz : ∀ᵐ a ∂volume, shadow μ a - shadow ν a = 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hpos (hi.sub' hj)).mp
    rw [integral_sub hi hj, hi', hj', he, sub_self]
  apply left_ext
  simpa only [hdiff, sub_eq_zero] using hz

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Hoeffding
