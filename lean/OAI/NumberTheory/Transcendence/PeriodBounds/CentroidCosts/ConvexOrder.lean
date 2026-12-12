module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Basic

/-!
# Call functions as coordinates on laws; convex order

We realize all convex functions on the real line decaying on the right
as call functions of measures (possibly of infinite mass),
and identify first and second moments in the probability case.

Slope/support arguments adapted from Ray.support
(`PeriodRelations.Adelic.KeySynthDrops`); credits as there as applicable.

Related: Schanuel.ShiftedLattice and Schanuel.ShiftedLattice.Moments (hinge average
method bypassing limits of probability measures).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {μ ν : Measure ℝ} {s : ℝ}

lemma curve_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ curve μ s :=
  integral_nonneg fun _ => posPart_nonneg _

lemma integrable_excess [IsFiniteMeasure μ] (h : Integrable id μ) (s : ℝ) :
    Integrable (fun z => (z - s)⁺) μ :=
  (h.sub (integrable_const _)).pos_part

lemma layer_excess (μ : Measure ℝ) (s : ℝ) :
    (∫⁻ z, ENNReal.ofReal (z - s)⁺ ∂μ) = ∫⁻ t in Ioi s, μ (Ioi t) := by
  have h : Antitone (fun t => μ (Ioi t)) :=
    fun _ _ h => measure_mono (Ioi_subset_Ioi h)
  rw [lintegral_eq_lintegral_meas_lt μ
    (.of_forall fun z => posPart_nonneg _) (by fun_prop),
    ← (measurePreserving_add_right volume s).setLIntegral_comp_preimage
      measurableSet_Ioi h.measurable,
    show (· + s) ⁻¹' Ioi s = Ioi (0 : ℝ) by ext; simp]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  apply congrArg (fun A => μ A)
  ext z
  change t < max (z - s) 0 ↔ t + s < z
  rw [lt_max_iff, or_iff_left (not_lt_of_ge (le_of_lt ht)), lt_sub_iff_add_lt]

lemma curve_hasDerivWithinAt_of_integrable [IsFiniteMeasure μ]
    (h : ∀ s : ℝ, Integrable (fun z => (z - s)⁺) μ) (s : ℝ) :
    HasDerivWithinAt (curve μ) (-μ.real (Ioi s)) (Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have he t : slope (curve μ) s t = ∫ z, ((z - t)⁺ - (z - s)⁺) / (t - s) ∂μ := by
    rw [slope_def_field, integral_div, integral_sub (h t) (h s)]
    rfl
  have hi : -μ.real (Ioi s) = ∫ z, (Ioi s).indicator (fun _ => (-1 : ℝ)) z ∂μ := by
    simp [integral_indicator measurableSet_Ioi]
  rw [funext he, hi]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun _ => by fun_prop) _ (integrable_const _)
  · apply Eventually.of_forall
    intro z
    by_cases hz : s < z
    · rw [indicator_of_mem (show z ∈ Ioi s from hz)]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)]
        with t (ht : s < t) (ht' : t < z)
      rw [posPart_eq_self.mpr (sub_nonneg.mpr ht'.le), posPart_eq_self.mpr (sub_nonneg.mpr hz.le),
        eq_div_iff (sub_ne_zero.mpr ht.ne')]
      ring
    rw [indicator_of_notMem (show z ∉ Ioi s from hz)]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
    rw [posPart_eq_zero.mpr (sub_nonpos.mpr ((le_of_not_gt hz).trans ht.le)),
      posPart_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hz)), sub_self, zero_div]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr ht.ne'))]
    exact (abs_max_sub_max_le_abs ..).trans (by rw [sub_sub_sub_cancel_left, abs_sub_comm])

lemma curve_hasDerivWithinAt [IsFiniteMeasure μ] (h : Integrable id μ) (s : ℝ) :
    HasDerivWithinAt (curve μ) (-μ.real (Ioi s)) (Ioi s) s :=
  curve_hasDerivWithinAt_of_integrable (integrable_excess h) s

lemma curve_inj_of_integrable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ s : ℝ, Integrable (fun z => (z - s)⁺) μ)
    (k : ∀ s : ℝ, Integrable (fun z => (z - s)⁺) ν) (e : curve μ = curve ν) :
    μ = ν := by
  refine Measure.ext_of_Iic _ _ fun s => ?_
  have d₁ := curve_hasDerivWithinAt_of_integrable h s
  rw [e] at d₁
  have d₂ := curve_hasDerivWithinAt_of_integrable k s
  have d := neg_inj.mp <| (d₁.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
    (d₂.derivWithin (uniqueDiffWithinAt_Ioi _))
  rw [← ofReal_measureReal (measure_ne_top μ _), ← ofReal_measureReal (measure_ne_top ν _),
    ← compl_Ioi, measureReal_compl measurableSet_Ioi, measureReal_compl measurableSet_Ioi,
    d, probReal_univ, probReal_univ]

lemma curve_inj [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Integrable id μ) (k : Integrable id ν) (e : curve μ = curve ν) :
    μ = ν :=
  curve_inj_of_integrable (integrable_excess h) (integrable_excess k) e

lemma curve_map {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} {f : Z → ℝ}
    (hf : AEMeasurable f ρ) (s : ℝ) :
    curve (ρ.map f) s = ∫ x, (f x - s)⁺ ∂ρ :=
  integral_map hf (by fun_prop)

lemma curve_map_neg (μ : Measure ℝ) (s : ℝ) :
    curve (μ.map Neg.neg) (-s) = ∫ z, (s - z)⁺ ∂μ := by
  rw [curve_map (by fun_prop)]; simp only [neg_sub_neg]

lemma curve_sub_reflect [IsProbabilityMeasure μ] (h : Integrable id μ) (s : ℝ) :
    curve μ s - curve (μ.map Neg.neg) (-s) = (∫ z, z ∂μ) - s := by
  rw [curve_map_neg, curve, ← integral_sub (integrable_excess h s)
    (show Integrable (fun z => (s - z)⁺) μ from ((integrable_const s).sub h).pos_part)]
  have e (z : ℝ) : (z - s)⁺ - (s - z)⁺ = z - s := by
    rw [← neg_sub z s]; exact posPart_sub_negPart _
  simp_rw [e]
  rw [integral_sub (show Integrable (fun z => z) μ from h) (integrable_const _), integral_const,
    probReal_univ, one_smul]

/-- Vanishing at the right end. -/
lemma tendsto_curve [IsFiniteMeasure μ] (h : Integrable id μ) :
    Tendsto (curve μ) atTop (𝓝 0) := by
  rw [← show (∫ _, (0 : ℝ) ∂μ) = 0 from integral_zero ..]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => (z - 0)⁺)
    (.of_forall fun _ => (integrable_excess h _).aestronglyMeasurable)
    _ (integrable_excess h 0)
  · refine .of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop z] with s hs
    exact (posPart_eq_zero.mpr (sub_nonpos.mpr hs)).symm
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _)]
    exact max_le_max_right _ (sub_le_sub_left hs _)

lemma tendsto_curve_add [IsProbabilityMeasure μ] (h : Integrable id μ) :
    Tendsto (fun s => curve μ s + s) atBot (𝓝 (∫ z, z ∂μ)) := by
  have hm : Integrable id (μ.map Neg.neg) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).mpr h.neg
  have l := ((tendsto_curve hm).comp tendsto_neg_atBot_atTop).const_add (∫ z, z ∂μ)
  rw [add_zero] at l
  apply l.congr
  intro s
  rw [Function.comp_apply]
  linarith only [curve_sub_reflect h s]

private lemma integrable_of_curve_add [IsProbabilityMeasure μ] {v : ℝ}
    (h : ∀ s : ℝ, Integrable (fun z => (z - s)⁺) μ)
    (l : Tendsto (fun s => curve μ s + s) atBot (𝓝 v)) :
    Integrable id μ := by
  have ln : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  let G (s z : ℝ) := (z - s)⁺ + s
  have hi s : Integrable (G s) μ := (h s).add (integrable_const _)
  refine integrable_of_tendsto (G := fun n => G (-n)) (.of_forall fun z => ?_)
    (fun n => (hi _).aestronglyMeasurable) ?_
  · apply tendsto_const_nhds.congr'
    filter_upwards [ln.eventually (eventually_le_atBot z)] with n hn
    simp only [G, posPart_eq_self.mpr (sub_nonneg.mpr hn), sub_add_cancel, id]
  have lt : Tendsto (fun n : ℕ => ∫⁻ z, ‖G (-n) z‖ₑ ∂μ) atTop
      (𝓝 <| ENNReal.ofReal (2 * curve μ 0 - v)) := by
    apply (ENNReal.continuous_ofReal.tendsto _ |>.comp
      ((l.comp ln).const_sub (2 * curve μ 0))).congr
    intro n
    rw [Function.comp_apply, Function.comp_apply,
      ← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    simp_rw [Real.norm_eq_abs]
    rw [integral_abs_eq_two_mul_integral_posPart_sub_integral (hi _)]
    have eq z : (G (-n) z)⁺ = (z - 0)⁺ := by
      change max (max _ _ + _) 0 = max (z - 0) 0
      rw [← max_add_add_right, sub_add_cancel, zero_add, max_assoc,
        max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg n)), sub_zero]
    simp_rw [eq]
    unfold G
    rw [integral_add (h _) (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl
  rw [lt.liminf_eq]
  exact ENNReal.ofReal_ne_top

section convex
variable {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)

/-- Right derivative of a convex function. -/
def rightSlope : StieltjesFunction ℝ where
  toFun t := derivWithin f (Ioi t) t
  mono' := monotoneOn_univ.mp (by simpa using hf.monotoneOn_rightDeriv)
  right_continuous' s := by
    apply tendsto_order.2
    constructor
    · intro r hr
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hr.trans_le (hf.monotoneOn_rightDeriv (by simp) (by simp) hy)
    intro r hr
    have l := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hf.hasDerivWithinAt_rightDeriv_of_mem_interior (x := s) (by simp))
    obtain ⟨t, (ht : s < t), htr⟩ := (Eventually.and (self_mem_nhdsWithin (s := Ioi s))
      (l.eventually (gt_mem_nhds hr))).exists
    have lt : Tendsto (fun z => slope f z t) (𝓝[≥] s) (𝓝 (slope f s t)) := by
      have hc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
      simp only [slope_def_field]
      exact ((tendsto_const_nhds.sub (hc.tendsto _)).div
        (tendsto_const_nhds.sub tendsto_id) (sub_ne_zero.mpr ht.ne')).mono_left nhdsWithin_le_nhds
    filter_upwards [lt.eventually (gt_mem_nhds htr),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with z hz hzt
    exact lt_of_le_of_lt
      (hf.rightDeriv_le_slope_of_mem_interior (by simp) trivial hzt) hz

-- Slope bounds as in Adelic Key Synth Drops, here at a general base point
-- with no Lipschitz hypothesis.
lemma rightSlope_le {s t : ℝ} (h : s < t) :
    rightSlope hf s ≤ slope f s t :=
  hf.rightDeriv_le_slope_of_mem_interior (by simp) trivial h

lemma leftSlope_le {s t : ℝ} (h : s < t) :
    slope f s t ≤ rightSlope hf t :=
  (hf.slope_le_leftDeriv_of_mem_interior trivial (by simp) h).trans
    (hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp))

lemma rightSlope_limit {l : Filter ℝ}
    (stable : ∀ c : ℝ, Tendsto (fun t => t + c) l l) {m : ℝ}
    (d : Tendsto (fun t => f (t + 1) - f t) l (𝓝 m)) :
    Tendsto (rightSlope hf) l (𝓝 m) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (d.comp (stable (-1))) d
    (fun t => ?_) (fun t => ?_)
  · simpa [slope_def_field] using leftSlope_le hf (show t + -1 < t by linarith)
  · simpa [slope_def_field] using rightSlope_le hf (show t < t + 1 by linarith)

lemma rightSlope_top (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (rightSlope hf) atTop (𝓝 0) := by
  refine rightSlope_limit hf (fun c => tendsto_atTop_add_const_right _ _ tendsto_id) ?_
  simpa using (h.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub h

lemma rightSlope_bot {v : ℝ}
    (h : Tendsto (fun t => f t + t) atBot (𝓝 v)) :
    Tendsto (rightSlope hf) atBot (𝓝 (-1)) := by
  refine rightSlope_limit hf (fun c => tendsto_atBot_add_const_right _ _ tendsto_id) ?_
  have d := ((h.comp (tendsto_atBot_add_const_right _ 1 tendsto_id)).sub h).sub_const 1
  rw [sub_self, zero_sub] at d
  exact d.congr fun x => by simp only [Function.comp_apply, id_eq]; ring

lemma curve_rightSlope (h : Tendsto f atTop (𝓝 0)) (s : ℝ) :
    Integrable (fun z => (z - s)⁺) (rightSlope hf).measure ∧
    curve (rightSlope hf).measure s = f s := by
  let S := rightSlope hf
  have c : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  let g (t : ℝ) := -S t
  have hg : Antitone g := S.mono.neg
  have nn (t : ℝ) : 0 ≤ g t := neg_nonneg.mpr (S.mono.ge_of_tendsto (rightSlope_top hf h) t)
  have l : Tendsto (fun b => ∫ t in s..b, g t) atTop (𝓝 (f s)) := by
    have t := h.const_sub (f s)
    rw [sub_zero] at t
    refine t.congr fun b => ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := -f) (f' := g)
      c.neg.continuousOn
      (fun x _ => (hf.hasDerivWithinAt_rightDeriv_of_mem_interior (x := x) (by simp)).neg)
      hg.intervalIntegrable, Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
  have hi : IntegrableOn g (Ioi s) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (f s) s
      (fun _ => hg.intervalIntegrable.1) tendsto_id ?_
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (nn _)]
    exact l
  have eq := tendsto_nhds_unique l (intervalIntegral_tendsto_integral_Ioi s hi tendsto_id)
  have hsq := layer_excess S.measure s
  simp_rw [S.measure_Ioi (rightSlope_top hf h), zero_sub] at hsq
  change _ = ∫⁻ t in Ioi s, ENNReal.ofReal (g t) at hsq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall nn)] at hsq
  change Integrable _ S.measure ∧ curve S.measure s = _
  constructor
  · refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ =>
      posPart_nonneg _)).mpr ?_⟩
    rw [hsq]
    exact ENNReal.ofReal_lt_top
  · rw [curve, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ =>
      posPart_nonneg _) (by fun_prop), hsq, ENNReal.toReal_ofReal (integral_nonneg nn), eq]

include hf in
/-- Calls with the two prescribed asymptotes. -/
lemma exists_curve (h : Tendsto f atTop (𝓝 0)) {v : ℝ}
    (l : Tendsto (fun s => f s + s) atBot (𝓝 v)) :
    ∃ μ : ProbabilityMeasure ℝ, Integrable id (μ : Measure ℝ) ∧ curve μ = f := by
  have : IsProbabilityMeasure (rightSlope hf).measure := by
    constructor
    rw [(rightSlope hf).measure_univ (rightSlope_bot hf l) (rightSlope_top hf h)]
    simp
  have c := curve_rightSlope hf h
  have e := funext fun s => (c s).2
  have hi := integrable_of_curve_add (fun s => (c s).1) (v := v) (by rwa [e])
  exact ⟨⟨_,this⟩, hi, e⟩

end convex

lemma curve_swap_int [SFinite μ] [SFinite ν]
    (h : ∀ s : ℝ, Integrable (fun z => (z - s)⁺) μ) :
    Integrable (curve μ) ν ↔
    ((∀ᵐ z ∂μ, Integrable (fun s => (z - s)⁺) ν) ∧
    Integrable (fun z => ∫ s, (z - s)⁺ ∂ν) μ) := by
  have c : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.1 - p.2)⁺) (μ.prod ν) := by fun_prop
  have e := (integrable_prod_iff' c).symm.trans (integrable_prod_iff c)
  simp only [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _),
    and_iff_right (Eventually.of_forall h)] at e
  exact e

lemma curve_swap [SFinite μ] [SFinite ν]
    (h : ∀ s : ℝ, Integrable (fun z => (z - s)⁺) μ) (hi : Integrable (curve μ) ν) :
    (∫ s, curve μ s ∂ν) = ∫ z, ∫ s, (z - s)⁺ ∂ν ∂μ := by
  symm
  apply integral_integral_swap
  refine (integrable_prod_iff' (by unfold Function.uncurry; fun_prop)).mpr
    ⟨.of_forall h, ?_⟩
  simp only [Function.uncurry, Real.norm_eq_abs,
    abs_of_nonneg (posPart_nonneg _)]
  exact hi

lemma integral_excess_strike (z s : ℝ) :
    (∫ t in Ioi s, (z - t)⁺) = (z - s)⁺ ^ 2 / 2 := by
  have e (t : ℝ) : (z - t)⁺ = (Iic z).indicator (fun t => z - t) t := by
    rcases le_or_gt t z with h | h
    · rw [indicator_of_mem (show t ∈ Iic z from h),
        posPart_eq_self.mpr (sub_nonneg.mpr h)]
    rw [indicator_of_notMem (show t ∉ Iic z from h.not_ge),
      posPart_eq_zero.mpr (sub_nonpos.mpr h.le)]
  simp_rw [e]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]
  rcases le_total z s with h | h
  · rw [Ioc_eq_empty_of_le h, e s |>.symm, posPart_eq_zero.mpr (sub_nonpos.mpr h)]
    simp
  rw [← intervalIntegral.integral_of_le h, e s |>.symm, posPart_eq_self.mpr (sub_nonneg.mpr h),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -((z - x)^2 / 2))
      _ (by apply Continuous.intervalIntegrable; fun_prop)]
  · ring
  · intro x _
    convert! ((((hasDerivAt_id' x).const_sub z).pow 2).div_const 2).neg using 1
    ring

lemma second_excess [IsFiniteMeasure μ] (h : Integrable id μ)
    (hi : IntegrableOn (curve μ) (Ioi s)) :
    Integrable (fun z => (z - s)⁺ ^ 2) μ ∧
    (∫ z, (z - s)⁺ ^ 2 ∂μ) = 2 * ∫ t in Ioi s, curve μ t := by
  have i := ((curve_swap_int (integrable_excess h)).mp hi).2
  simp_rw [integral_excess_strike] at i
  refine ⟨?_, ?_⟩
  · simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using i.const_mul 2
  · rw [curve_swap (integrable_excess h) hi]
    simp_rw [integral_excess_strike]
    rw [integral_div]
    ring

lemma curve_zero_iff [IsFiniteMeasure μ] (h : Integrable id μ) :
    curve μ s = 0 ↔ ∀ᵐ z ∂μ, z ≤ s := by
  rw [curve, integral_eq_zero_iff_of_nonneg (fun _ => posPart_nonneg _) (integrable_excess h s)]
  simp [Filter.EventuallyEq, posPart_eq_zero]

lemma convexOn_curve [IsFiniteMeasure μ] (h : Integrable id μ) :
    ConvexOn ℝ univ (curve μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [curve, curve, curve, ← integral_smul, ← integral_smul]
  refine le_trans ?_ (integral_add ((integrable_excess h x).smul a)
      ((integrable_excess h y).smul b)).le
  refine integral_mono (integrable_excess h _)
    (((integrable_excess h x).smul a).add ((integrable_excess h y).smul b)) (fun z => ?_)
  have c : ConvexOn ℝ univ (fun t => (z - t)⁺) :=
    ((convexOn_const z convex_univ).sub (concaveOn_id convex_univ)).sup
      (convexOn_const 0 convex_univ)
  exact c.2 (mem_univ x) (mem_univ y) ha hb hab

lemma continuous_curve [IsFiniteMeasure μ] (h : Integrable id μ) : Continuous (curve μ) :=
  continuousOn_univ.mp ((convexOn_curve h).continuousOn isOpen_univ)

section order
variable {f : ℝ → ℝ}

private lemma against_neg (hc : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (fun x => f (-x)) :=
  hc.comp_linearMap (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ))

lemma exists_put (hc : ConvexOn ℝ univ f)
    (h : Tendsto f atBot (𝓝 0)) :
    ∃ σ : Measure ℝ, SFinite σ ∧
      (∀ z, Integrable (fun s => (z - s)⁺) σ) ∧
      ∀ z, (∫ s, (z - s)⁺ ∂σ) = f z := by
  have k := against_neg hc
  have d z := curve_rightSlope k (h.comp tendsto_neg_atTop_atBot) (-z)
  refine ⟨(rightSlope k).measure.map Neg.neg, inferInstance, fun z => ?_, fun z => ?_⟩
  · refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
    simpa only [Function.comp_def, sub_neg_eq_add, add_comm _ z] using (d z).1
  rw [integral_map (by fun_prop) (by fun_prop)]
  simpa only [curve, sub_neg_eq_add, add_comm _ z, neg_neg] using (d z).2

lemma convex_positive (hc : ConvexOn ℝ (Ici 0) f)
    (hm : MonotoneOn f (Ici 0)) :
    ConvexOn ℝ univ (fun z => f z⁺) := by
  have e : (fun z : ℝ => z⁺) '' univ = Ici 0 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z,-,rfl⟩
      exact posPart_nonneg z
    · intro z hz
      exact ⟨z,trivial,posPart_eq_self.mpr hz⟩
  rw [← e] at hc hm
  exact hc.comp ((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)) hm

/-- Strike comparison implies increasing convex order on positive parts. -/
lemma increasing_of_curve [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Integrable id μ) (k : Integrable id ν)
    (b : ∀ s, 0 ≤ s → curve μ s ≤ curve ν s)
    (hc : ConvexOn ℝ (Ici 0) f) (hm : MonotoneOn f (Ici 0))
    (hf : Integrable (fun z => f z⁺) ν) :
    Integrable (fun z => f z⁺) μ ∧
    (∫ z, f z⁺ ∂μ) ≤ ∫ z, f z⁺ ∂ν := by
  have c : ConvexOn ℝ univ (fun z => f z⁺ - f 0) :=
    (convex_positive hc hm).sub (concaveOn_const (f 0) convex_univ)
  have l : Tendsto (fun z => f z⁺ - f 0) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot 0] with z hz
    rw [posPart_eq_zero.mpr hz, sub_self]
  obtain ⟨σ,hσ,i,e⟩ := exists_put c l
  have hs := e 0
  rw [posPart_zero, sub_self, integral_eq_zero_iff_of_nonneg
    (fun _ => posPart_nonneg _) (i 0)] at hs
  have hb : curve μ ≤ᵐ[σ] curve ν := hs.mono fun s hs =>
    b s (sub_nonpos.mp (posPart_eq_zero.mp hs))
  have iv : Integrable (curve ν) σ := by
    refine (curve_swap_int (integrable_excess k)).mpr ⟨.of_forall i, ?_⟩
    simp_rw [e]
    exact hf.sub (integrable_const _)
  have iu := iv.mono_nonneg (continuous_curve h).aestronglyMeasurable
    (.of_forall (curve_nonneg μ)) hb
  have ii := ((curve_swap_int (integrable_excess h)).mp iu).2
  simp_rw [e] at ii
  have j : Integrable (fun z => f z⁺) μ := by
    exact (ii.add (integrable_const (f 0))).congr (.of_forall fun _ => sub_add_cancel ..)
  refine ⟨j, ?_⟩
  have q := integral_mono_ae iu iv hb
  rw [curve_swap (integrable_excess h) iu,
    curve_swap (integrable_excess k) iv] at q
  simp_rw [e] at q
  simpa only [integral_sub j (integrable_const _), integral_sub hf (integrable_const _),
    integral_const, probReal_univ, sub_le_sub_iff_right] using q

lemma increasing_nonneg_of_curve [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Integrable id μ) (k : Integrable id ν)
    (hmμ : ∀ᵐ z ∂μ, 0 ≤ z) (hmν : ∀ᵐ z ∂ν, 0 ≤ z)
    (b : ∀ s, 0 ≤ s → curve μ s ≤ curve ν s)
    (hc : ConvexOn ℝ (Ici 0) f) (hm : MonotoneOn f (Ici 0))
    (hf : Integrable f ν) :
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ ∫ z, f z ∂ν := by
  have e {ρ : Measure ℝ} (hm : ∀ᵐ z ∂ρ, 0 ≤ z) :
      (fun z => f z⁺) =ᵐ[ρ] f :=
    hm.mono fun z hz => congrArg f (posPart_eq_self.mpr hz)
  rw [← integrable_congr (e hmμ), ← integral_congr_ae (e hmμ),
    ← integral_congr_ae (e hmν)]
  exact increasing_of_curve h k b hc hm (hf.congr (e hmν).symm)

private lemma at_posPart [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Integrable id μ) (k : Integrable id ν)
    (b : ∀ s, curve μ s ≤ curve ν s)
    (hc : ConvexOn ℝ univ f) (h0 : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (hf : Integrable f ν) :
    Integrable (fun z => f z⁺) μ ∧ Integrable (fun z => f z⁺) ν ∧
    (∫ z, f z⁺ ∂μ) ≤ ∫ z, f z⁺ ∂ν := by
  have c := hc.subset (subset_univ _) (convex_Ici (0 : ℝ))
  have m : MonotoneOn f (Ici 0) := by
    intro x hx y _ hxy
    exact (hc.le_max_of_mem_Icc trivial trivial
      (show x ∈ Icc (0 : ℝ) y from ⟨hx,hxy⟩)).trans
        (max_le (h0.le.trans (hn y)) le_rfl)
  have i : Integrable (fun z => f z⁺) ν := by
    refine hf.mono_nonneg (continuousOn_univ.mp
      ((convex_positive c m).continuousOn isOpen_univ)).aestronglyMeasurable
      (.of_forall fun z => hn z⁺) (.of_forall fun z => ?_)
    rcases le_total z 0 with hz | hz
    · rw [posPart_eq_zero.mpr hz, h0]
      exact hn _
    rw [posPart_eq_self.mpr hz]
  have q := increasing_of_curve h k (fun s _ => b s) c m i
  exact ⟨q.1,i,q.2⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma error_order
    (h : Integrable id μ) (k : Integrable id ν)
    (b : ∀ s, curve μ s ≤ curve ν s)
    (d : ∀ s, curve (μ.map Neg.neg) s ≤ curve (ν.map Neg.neg) s)
    (hc : ConvexOn ℝ univ f) (h0 : f 0 = 0) (hn : ∀ z, 0 ≤ f z)
    (hf : Integrable f ν) :
    Integrable f μ ∧ (∫ z, f z ∂μ) ≤ ∫ z, f z ∂ν := by
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure (ν.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  obtain ⟨i,j,p⟩ := at_posPart h k b hc h0 hn hf
  have q := at_posPart
    (measurableEmbedding_neg.integrable_map_iff.mpr h.neg)
    (measurableEmbedding_neg.integrable_map_iff.mpr k.neg) d (against_neg hc)
    (by rwa [neg_zero]) (fun z => hn (-z))
    (measurableEmbedding_neg.integrable_map_iff.mpr (by simpa [Function.comp_def]))
  simp only [measurableEmbedding_neg.integral_map,
    measurableEmbedding_neg.integrable_map_iff, Function.comp_def] at q
  have e : f = fun z => f z⁺ + f (-(-z)⁺) := by
    funext z
    rcases le_total z 0 with hz | hz
    · rw [posPart_eq_zero.mpr hz, h0, zero_add,
        posPart_eq_self.mpr (neg_nonneg.mpr hz), neg_neg]
    rw [posPart_eq_self.mpr hz, posPart_eq_zero.mpr (neg_nonpos.mpr hz),
      neg_zero, h0, add_zero]
  rw [e, integral_add i q.1, integral_add j q.2.1]
  exact ⟨i.add q.1, add_le_add p q.2.2⟩

lemma mean_le_of_curve
    (h : Integrable id μ) (k : Integrable id ν)
    (b : ∀ s, curve μ s ≤ curve ν s) :
    (∫ z, z ∂μ) ≤ ∫ z, z ∂ν :=
  le_of_tendsto_of_tendsto' (tendsto_curve_add h) (tendsto_curve_add k)
    (fun s => add_le_add_left (b s) s)

lemma convexOrder_of_mean_curve
    (h : Integrable id μ) (k : Integrable id ν)
    (e : (∫ z, z ∂μ) = ∫ z, z ∂ν)
    (b : ∀ s, curve μ s ≤ curve ν s) :
    ConvexOrder μ ν := by
  intro f hc hf
  have d s : curve (μ.map Neg.neg) s ≤ curve (ν.map Neg.neg) s := by
    have g := curve_sub_reflect h (-s)
    have g' := curve_sub_reflect k (-s)
    rw [neg_neg, e] at g
    rw [neg_neg] at g'
    linarith only [g, g', b (-s)]
  let a := rightSlope hc 0
  let l (z : ℝ) := a * z + f 0
  have lc : ConcaveOn ℝ univ l := by
    refine ⟨convex_univ, fun x _ y _ v w _ _ hvw => ?_⟩
    simp only [l, smul_eq_mul]
    exact le_of_eq (by linear_combination f 0 * hvw)
  -- As Drops.support, no Lipschitz hypothesis here.
  have m z : 0 ≤ f z - l z := by
    rcases lt_trichotomy 0 z with hz | rfl | hz
    · have g := rightSlope_le hc hz
      rw [slope_def_field, sub_zero, le_div_iff₀ hz] at g
      unfold l
      linarith only [g]
    · simp [l]
    · have g := leftSlope_le hc hz
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hz)] at g
      unfold l
      linarith only [g]
  have i : Integrable l μ := (h.const_mul _).add (integrable_const _)
  have j : Integrable l ν := (k.const_mul _).add (integrable_const _)
  have leq : (∫ z, l z ∂μ) = ∫ z, l z ∂ν := by
    change Integrable (fun z => z) μ at h
    change Integrable (fun z => z) ν at k
    unfold l
    rw [integral_add (h.const_mul _) (integrable_const _),
      integral_add (k.const_mul _) (integrable_const _), integral_const, integral_const,
      probReal_univ, probReal_univ, integral_const_mul, integral_const_mul, e]
  obtain ⟨i',p⟩ := error_order h k b d (hc.sub lc) (by simp [l]) m (hf.sub j)
  have hi : Integrable f μ := by
    simpa only [sub_add_cancel] using i'.add i
  refine ⟨hi, ?_⟩
  rwa [integral_sub' hi i, integral_sub' hf j, leq, sub_le_sub_iff_right] at p

omit [IsProbabilityMeasure μ] in
lemma ConvexOrder.curve_le (b : ConvexOrder μ ν) (k : Integrable id ν) (s : ℝ) :
    curve μ s ≤ curve ν s :=
  (b (fun z => (z - s)⁺)
    (((convexOn_id convex_univ).sub (concaveOn_const s convex_univ)).sup
      (convexOn_const 0 convex_univ)) (integrable_excess k s)).2

omit [IsProbabilityMeasure μ] in
lemma ConvexOrder.curve_neg_le (b : ConvexOrder μ ν) (k : Integrable id ν) (s : ℝ) :
    curve (μ.map Neg.neg) s ≤ curve (ν.map Neg.neg) s := by
  rw [← neg_neg s, curve_map_neg, curve_map_neg]
  exact (b (fun z => (-s - z)⁺)
    (((convexOn_const _ convex_univ).sub (concaveOn_id convex_univ)).sup
      (convexOn_const 0 convex_univ))
    (((integrable_const _).sub k).pos_part)).2

lemma convexOrder_iff_curve (h : Integrable id μ) (k : Integrable id ν) :
    ConvexOrder μ ν ↔
    (∀ s, curve μ s ≤ curve ν s) ∧
    (∀ s, curve (μ.map Neg.neg) s ≤ curve (ν.map Neg.neg) s) := by
  refine ⟨fun b => ⟨b.curve_le k, b.curve_neg_le k⟩, ?_⟩
  rintro ⟨b,d⟩
  refine convexOrder_of_mean_curve h k ((mean_le_of_curve h k b).antisymm ?_) b
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure (ν.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have q := mean_le_of_curve (measurableEmbedding_neg.integrable_map_iff.mpr h.neg)
    (measurableEmbedding_neg.integrable_map_iff.mpr k.neg) d
  simpa only [measurableEmbedding_neg.integral_map, integral_neg (f := fun z : ℝ => z), neg_le_neg_iff] using q

end order
