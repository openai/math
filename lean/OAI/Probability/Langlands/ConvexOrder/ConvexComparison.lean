module

public import OAI.Probability.Langlands.Call
import OAI.Analysis.Langlands.ConvexSlope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Convex order for general tests

We express the excess of a convex function above a tangent line as a positive integral
of hinges against the Stieltjes measure of the right slope.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OAI.Probability.Langlands.ConvexOrder

open Analysis.Langlands

variable {f : ℝ → ℝ}

private lemma cts (hf : ConvexOn ℝ univ f) : Continuous f :=
  continuousOn_univ.mp (hf.continuousOn isOpen_univ)

section

variable (hf : ConvexOn ℝ univ f)
local notation "ρ" => StieltjesFunction.measure (rightSlope.stieltjes hf)
local notation "s" => rightSlope f

private lemma rho_Ioc {a b : ℝ} (h : a ≤ b) :
    (ρ).real (Ioc a b) = s b - s a := by
  rw [Measure.real, StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((rightSlope.stieltjes hf).mono h))]
  rfl

private lemma rho_both {a b : ℝ} (hab : a ≤ b) :
    ((∫ t in Ioc a b, t-a ∂ρ) = f a - f b - s b * (a-b)) ∧
    ((∫ t in Ioc a b, b-t ∂ρ) = f b - f a - s a * (b-a)) := by
  let μ := (ρ).restrict (Ioc a b)
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ]; rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have i : Integrable (fun x ↦ x) μ :=
    continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have first : (∫ t, t-a ∂μ) = f a - f b - s b * (a-b) := by
    calc
      _ = callPayoff μ a - callPayoff μ b := by
        rw [callPayoff, callPayoff, ← integral_sub (integrable_hinge i _) (integrable_hinge i _)]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [max_eq_left (sub_nonneg.mpr ht.1.le), max_eq_right (sub_nonpos.mpr ht.2), sub_zero]
      _ = ∫ t in a..b, μ.real (Ioi t) := (callSecants_callPayoff i).sub_eq_integral ..
      _ = ∫ t in a..b, s b - s t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab]
        intro t ht
        dsimp only [μ]
        rw [measureReal_restrict_apply measurableSet_Ioi,
          show Ioi t ∩ Ioc a b = Ioc t b from Set.ext fun _ ↦
            ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,ht.1.trans_lt h.1,h.2⟩⟩]
        exact rho_Ioc hf ht.2
      _ = _ := by
        have is : IntervalIntegrable s volume a b := (rightSlope.mono hf).intervalIntegrable
        rw [intervalIntegral.integral_sub intervalIntegrable_const is,
          intervalIntegral.integral_const, intervalIntegral.integral_eq_sub_of_hasDeriv_right
          (cts hf).continuousOn (fun t _ ↦ rightSlope.hasDeriv hf t) is, smul_eq_mul]
        ring
  refine ⟨first, ?_⟩
  rw [integral_sub i (integrable_const _), setIntegral_const, rho_Ioc hf hab, smul_eq_mul] at first
  rw [integral_sub (integrable_const _) i, setIntegral_const, rho_Ioc hf hab, smul_eq_mul]
  linarith

private def hinge (x t : ℝ) : ℝ≥0∞ :=
  if t ≤ 0 then ENNReal.ofReal (t-x) else ENNReal.ofReal (x-t)

private def gap (f : ℝ → ℝ) (x : ℝ) := f x - f 0 - rightSlope f 0 * x

include hf in
private lemma gap_nonneg (x : ℝ) : 0 ≤ gap f x := by
  unfold gap
  linarith [rightSlope.support hf 0 x]

private lemma gap_rep (x : ℝ) :
    ENNReal.ofReal (gap f x) = ∫⁻ t, hinge x t ∂ρ := by
  rw [gap]
  rcases le_total x 0 with hx|hx
  · have i : IntegrableOn (fun t ↦ t-x) (Ioc x 0) ρ :=
      (continuous_id.sub continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [show f x - f 0 - s 0*x = _ from (by simpa using (rho_both hf hx).1.symm :
      _ = ∫ t in Ioc x 0, t-x ∂ρ), ofReal_integral_eq_lintegral_ofReal i.integrable,
      ← lintegral_indicator measurableSet_Ioc]
    · congr 1
      ext t
      unfold hinge
      simp only [indicator, mem_Ioc]
      split_ifs <;> first | rfl | symm; exact ENNReal.ofReal_of_nonpos (by grind) | grind
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using sub_nonneg.mpr ht.1.le
  · have i : IntegrableOn (fun t ↦ x-t) (Ioc 0 x) ρ :=
      (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [show f x - f 0 - s 0*x = _ from (by simpa using (rho_both hf hx).2.symm :
      _ = ∫ t in Ioc 0 x, x-t ∂ρ), ofReal_integral_eq_lintegral_ofReal i.integrable,
      ← lintegral_indicator measurableSet_Ioc]
    · congr 1
      ext t
      unfold hinge
      simp only [indicator, mem_Ioc]
      split_ifs <;> first | rfl | symm; exact ENNReal.ofReal_of_nonpos (by grind) | grind
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using sub_nonneg.mpr ht.2

private def prem (μ : Measure ℝ) (t : ℝ) : ℝ :=
  callPayoff μ t - if t ≤ 0 then (∫ x, x ∂μ) - μ.real univ * t else 0

private lemma lintegral_call {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    ENNReal.ofReal (callPayoff μ t) = ∫⁻ x, ENNReal.ofReal (x-t) ∂μ := by
  rw [callPayoff, ofReal_integral_eq_lintegral_ofReal (integrable_hinge hμ t)
    (.of_forall fun _ ↦ le_max_right _ _)]
  simp

private lemma prem_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    prem μ t = if t ≤ 0 then callPayoff (μ.map Neg.neg) (-t) else callPayoff μ t := by
  unfold prem
  rw [← callPayoff_sub_reflect hμ]
  split <;> simp

private lemma prem_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    0 ≤ prem μ t := by
  rw [prem_eq hμ]
  split <;> exact callPayoff_nonneg ..

private lemma gap_lintegral {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    (∫⁻ x, ENNReal.ofReal (gap f x) ∂μ) =
      ∫⁻ t, ENNReal.ofReal (prem μ t) ∂ρ := by
  simp only [gap_rep hf]
  rw [lintegral_lintegral_swap]
  · congr 1
    ext t
    rw [prem_eq hμ]
    split
    · rename_i ht
      rw [lintegral_call (integrable_id_map_neg hμ), lintegral_map (by fun_prop) measurable_neg]
      simp [hinge, ht, sub_eq_add_neg, add_comm]
    · rename_i ht
      rw [lintegral_call hμ]
      simp [hinge, ht]
  · unfold Function.uncurry hinge
    exact Measurable.aemeasurable
      (Measurable.ite (measurableSet_le measurable_snd measurable_const) (by fun_prop) (by fun_prop))

include hf
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma integrable_iff (hμ : Integrable id μ) :
    Integrable f μ ↔ (∫⁻ t, ENNReal.ofReal (prem μ t) ∂ρ) < ⊤ := by
  have hm : Continuous (gap f) :=
    ((cts hf).sub continuous_const).sub (continuous_const.mul continuous_id)
  rw [← gap_lintegral hf hμ, ← hasFiniteIntegral_iff_ofReal
    (.of_forall (gap_nonneg hf)), ← show Integrable (gap f) μ ↔ _ from
      and_iff_right hm.aestronglyMeasurable]
  unfold gap
  refine ⟨fun i ↦ (i.sub (integrable_const _)).sub (hμ.const_mul _), fun i ↦ ?_⟩
  exact ((i.add (hμ.const_mul (s 0))).add (integrable_const (f 0))).congr (.of_forall fun x ↦ by simp)

private lemma compare_iff (hμ : Integrable id μ) (hν : Integrable id ν)
    (iμ : Integrable f μ) (iν : Integrable f ν) (hm : μ.real univ = ν.real univ)
    (he : (∫ x, x ∂μ) = ∫ x, x ∂ν) :
    (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν) ↔
      (∫⁻ t, ENNReal.ofReal (prem μ t) ∂ρ) ≤ ∫⁻ t, ENNReal.ofReal (prem ν t) ∂ρ := by
  have jμ : Integrable (gap f) μ := (iμ.sub (integrable_const _)).sub (hμ.const_mul _)
  have jν : Integrable (gap f) ν := (iν.sub (integrable_const _)).sub (hν.const_mul _)
  rw [← gap_lintegral hf hμ, ← gap_lintegral hf hν,
    ← ofReal_integral_eq_lintegral_ofReal jμ (.of_forall (gap_nonneg hf)),
    ← ofReal_integral_eq_lintegral_ofReal jν (.of_forall (gap_nonneg hf)),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg (gap_nonneg hf))]
  unfold gap
  change Integrable (fun x ↦ x) _ at hμ hν
  rw [integral_sub (show Integrable (fun x ↦ f x - f 0) μ from iμ.sub (integrable_const _)) (hμ.const_mul _),
    integral_sub (show Integrable (fun x ↦ f x - f 0) ν from iν.sub (integrable_const _)) (hν.const_mul _)]
  simp only [integral_sub iμ (integrable_const _), integral_sub iν (integrable_const _),
    integral_const_mul _ (fun x : ℝ ↦ x), integral_const, hm, he, sub_le_sub_iff_right]

private lemma rho_unique (hstrict : StrictConvexOn ℝ univ f)
    (hμ : Integrable id μ) (hν : Integrable id ν) (he : callPayoff μ =ᵐ[ρ] callPayoff ν) : μ = ν := by
  have hs : StrictMono s := by
    intro a b hab
    obtain ⟨c,hac,hcb⟩ := exists_between hab
    apply (rightSlope.le_slope hf hac).trans_lt
    refine lt_of_lt_of_le ?_ (rightSlope.slope_le hf hcb)
    rw [slope_def_field, slope_def_field]
    exact hstrict.slope_strict_mono_adjacent (mem_univ _) (mem_univ _) hac hcb
  refine measure_ext_of_callPayoff hμ hν fun t ↦ tendsto_nhds_unique_of_frequently_eq
    ((continuous_callPayoff hμ).tendsto t) ((continuous_callPayoff hν).tendsto t) ?_
  intro h
  obtain ⟨l,u,ht,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have hm : ∃ᵐ x ∂ρ, x ∈ Ioc l t := frequently_ae_iff.mpr (by
    change ρ (Ioc l t) ≠ 0
    rw [StieltjesFunction.measure_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hs ht.1))).ne')
  obtain ⟨x,hx,hxe⟩ := (hm.and_eventually he).exists
  exact hsub ⟨hx.1,hx.2.trans_lt ht.2⟩ hxe

end

variable {μ ν : Measure ℝ}

private lemma prem_le (h : ConvexOrder μ ν) (t : ℝ) :
    prem μ t ≤ prem ν t := by
  rw [prem,prem,h.mean,h.mass,sub_le_sub_iff_right]
  exact h.call_le _

lemma integrable (h : ConvexOrder μ ν) (hf : ConvexOn ℝ univ f)
    (hi : Integrable f ν) : Integrable f μ := by
  have := h.finite_left
  have := h.finite_right
  rw [integrable_iff hf h.integrable_left]
  exact lt_of_le_of_lt (lintegral_mono (fun t ↦ ENNReal.ofReal_le_ofReal (h.prem_le t)))
    ((integrable_iff hf h.integrable_right).mp hi)

lemma integral_le (h : ConvexOrder μ ν) (hf : ConvexOn ℝ univ f)
    (hi : Integrable f ν) : (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
  have := h.finite_left
  have := h.finite_right
  rw [compare_iff hf h.integrable_left h.integrable_right (h.integrable hf hi) hi h.mass h.mean]
  exact lintegral_mono (fun t ↦ ENNReal.ofReal_le_ofReal (h.prem_le t))

lemma eq_of_ge (h : ConvexOrder μ ν) (hf : StrictConvexOn ℝ univ f)
    (hi : Integrable f ν) (hle : (∫ x, f x ∂ν) ≤ ∫ x, f x ∂μ) : μ = ν := by
  have := h.finite_left
  have := h.finite_right
  have hj := h.integrable hf.convexOn hi
  rw [compare_iff hf.convexOn h.integrable_right h.integrable_left hi hj h.mass.symm h.mean.symm] at hle
  have hm : Measurable (prem ν) := (continuous_callPayoff h.integrable_right).measurable.sub
    (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const)
  have he := ae_eq_of_ae_le_of_lintegral_le
    (.of_forall fun t ↦ ENNReal.ofReal_le_ofReal (h.prem_le t))
    (((integrable_iff hf.convexOn h.integrable_left).mp hj).ne)
    hm.ennreal_ofReal.aemeasurable hle
  apply rho_unique hf.convexOn hf h.integrable_left h.integrable_right
  filter_upwards [he] with t ht
  have hh : prem μ t = prem ν t := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (prem_nonneg h.integrable_left t)
      (prem_nonneg h.integrable_right t)]
    exact ht
  rwa [prem, prem, h.mean, h.mass, sub_left_inj] at hh

lemma integral_lt (h : ConvexOrder μ ν) (hne : μ ≠ ν)
    (hf : StrictConvexOn ℝ univ f) (hi : Integrable f ν) :
    (∫ x, f x ∂μ) < ∫ x, f x ∂ν :=
  lt_of_not_ge fun hle ↦ hne (h.eq_of_ge hf hi hle)


lemma lintegral_le (h : ConvexOrder μ ν) (hf : ConvexOn ℝ univ f) (hn : 0 ≤ f) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  refine le_of_not_gt fun hgt ↦ ?_
  have i : Integrable f ν := ⟨(cts hf).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr (hgt.trans_le le_top)⟩
  apply hgt.not_ge
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall hn),
    ← ofReal_integral_eq_lintegral_ofReal (h.integrable hf i) (.of_forall hn)]
  exact ENNReal.ofReal_le_ofReal (h.integral_le hf i)

lemma ae_le (h : ConvexOrder μ ν) (hf : ConvexOn ℝ univ f) {t : ℝ} (hle : ∀ᵐ x ∂ν, f x ≤ t) :
    ∀ᵐ x ∂μ, f x ≤ t := by
  have hg : ConvexOn ℝ univ (fun x ↦ max (f x - t) 0) :=
    (hf.add (convexOn_const (-t) convex_univ)).sup (convexOn_const 0 convex_univ)
  have z : (fun x ↦ max (f x - t) 0) =ᵐ[ν] 0 :=
    hle.mono fun _ hx ↦ max_eq_right (sub_nonpos.mpr hx)
  have i := (integrable_zero _ _ _).congr z.symm
  have nn : 0 ≤ᵐ[μ] (fun x ↦ max (f x - t) 0) := .of_forall fun _ ↦ le_max_right _ _
  have e := le_antisymm ((h.integral_le hg i).trans_eq (integral_eq_zero_of_ae z))
    (integral_nonneg_of_ae nn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nn (h.integrable hg i)).mp e] with x hx
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx)

lemma eLpNorm_le (h : ConvexOrder μ ν) (hf : ConvexOn ℝ univ f) (hn : 0 ≤ f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : eLpNorm f p μ ≤ eLpNorm f p ν := by
  have hm (τ : Measure ℝ) : AEStronglyMeasurable f τ := (cts hf).aestronglyMeasurable
  by_cases hp' : p = ∞
  · rw [hp', eLpNorm_exponent_top (hm μ), eLpNorm_exponent_top (hm ν)]
    by_cases he : eLpNormEssSup f ν = ∞
    · rw [he]; exact le_top
    have hle : ∀ᵐ x ∂ν, f x ≤ (eLpNormEssSup f ν).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := f)] with x hx
      simpa [Real.norm_of_nonneg (hn x)] using ENNReal.toReal_mono he hx
    rw [← ENNReal.ofReal_toReal he]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [h.ae_le hf hle] with x hx
    rwa [Real.norm_of_nonneg (hn x)]
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' (hm μ),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' (hm ν)]
  have ee (x) : ‖f x‖ₑ ^ p.toReal = ENNReal.ofReal (f x ^ p.toReal) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (hn x), ENNReal.ofReal_rpow_of_nonneg (hn x)
      ENNReal.toReal_nonneg]
  simp only [ee]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  refine h.lintegral_le ⟨convex_univ, ?_⟩ (fun x ↦ Real.rpow_nonneg (hn x) _)
  intro x hx y hy a b ha hb hab
  exact (Real.rpow_le_rpow (hn _) (hf.2 hx hy ha hb hab) ENNReal.toReal_nonneg).trans
    ((convexOn_rpow hp1).2 (hn x) (hn y) ha hb hab)

lemma eLpNorm_id_le (h : ConvexOrder μ ν) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm id p μ ≤ eLpNorm id p ν := by
  rw [← eLpNorm_norm (μ := μ) id continuous_id.aestronglyMeasurable,
    ← eLpNorm_norm (μ := ν) id continuous_id.aestronglyMeasurable]
  exact h.eLpNorm_le convexOn_univ_norm (fun x ↦ norm_nonneg _) hp

lemma refl (μ : Measure ℝ) [IsFiniteMeasure μ] (h : Integrable id μ) : ConvexOrder μ μ :=
  ⟨inferInstance, inferInstance, h, h, rfl, rfl, fun _ ↦ le_rfl⟩

lemma trans {ρ : Measure ℝ} (h : ConvexOrder μ ν) (k : ConvexOrder ν ρ) : ConvexOrder μ ρ :=
  ⟨h.finite_left, k.finite_right, h.integrable_left, k.integrable_right, h.mass.trans k.mass,
   h.mean.trans k.mean, fun t ↦ (h.call_le t).trans (k.call_le t)⟩

lemma antisymm (h : ConvexOrder μ ν) (k : ConvexOrder ν μ) : μ = ν := by
  have := h.finite_left
  have := h.finite_right
  exact measure_ext_of_callPayoff h.integrable_left h.integrable_right
    (fun t ↦ (h.call_le t).antisymm (k.call_le t))

end OAI.Probability.Langlands.ConvexOrder
