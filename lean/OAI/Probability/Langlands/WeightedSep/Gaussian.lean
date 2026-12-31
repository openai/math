module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Standard normal calculations

The elementary integral for the angle cost in weighted separation, following Lemma "kraft:angle".
-/

namespace OAI.Probability.Langlands.WeightedSep

open ProbabilityTheory MeasureTheory Real Set

local notation "γ" => gaussianReal 0 1
private noncomputable abbrev φ := gaussianPDFReal 0 1

private noncomputable def f (t u : ℝ) := |u| * φ (-u * t)

private lemma radial_integral {b : ℝ} (hb : 0 < b) :
    (∫ u : ℝ, |u| * exp (-b * u ^ 2)) = 2 * (2 * b)⁻¹ := by
  have half : (∫ u in Ioi (0 : ℝ), u * exp (-b * u ^ 2)) = (2 * b)⁻¹ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    exact integral_mul_cexp_neg_mul_sq (by simpa)
  rw [← half, ← integral_comp_abs]
  simp

private lemma inner (t : ℝ) :
    (∫ u, f t u ∂γ) = (1 / π) * (1 / (1 + t ^ 2)) := by
  let b := (1 + t ^ 2) / 2
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e (u : ℝ) : φ u • f t u = (2 * π)⁻¹ * (|u| * exp (-b * u ^ 2)) := by
    rw [show -b * u ^ 2 = -(u ^ 2) / 2 + -((-u * t) ^ 2) / 2 by dsimp [b]; ring, exp_add]
    simp only [smul_eq_mul, f, φ, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    conv_rhs => rw [← Real.sq_sqrt (show 0 ≤ 2 * π by positivity)]
    ring
  change (∫ u, φ u • f t u) = _
  simp_rw [e]
  rw [integral_const_mul, radial_integral (by unfold b; positivity)]
  dsimp [b]
  field_simp

private lemma cont : Continuous (fun t : ℝ => 1 / (1 + t ^ 2)) :=
  continuous_const.div (by fun_prop) (by intro; positivity)

private lemma swapped {s : ℝ} (hs : 0 ≤ s) :
    (∫ u, ∫ t in Ioc 0 s, f t u ∂volume ∂γ) = arctan s / π := by
  have h : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 s)).prod γ) := by
    have hc : Continuous (Function.uncurry f) := by
      unfold Function.uncurry f φ
      rw [gaussianPDFReal_def]
      fun_prop
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun t => ?_
      by_contra hi
      have := integral_undef hi
      change (∫ u, f t u ∂γ) = 0 at this
      rw [inner] at this
      exact (by positivity : (1 / π) * (1 / (1 + t ^ 2)) ≠ 0) this
    · have e (t u : ℝ) : ‖Function.uncurry f (t,u)‖ = f t u :=
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg ..))
      simp_rw [e, inner]
      exact (continuous_const.mul cont).integrableOn_Ioc
  rw [← integral_integral_swap h]
  simp_rw [inner]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_arctan x)
      (cont.intervalIntegrable ..), arctan_zero]
  ring

private def region (s : ℝ) := {p : ℝ × ℝ | ¬ (0 < p.1 ↔ 0 < p.1 + s * p.2)}

private lemma slice {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    (∫ x, (region s).indicator (1 : ℝ × ℝ → ℝ) (x,u) ∂γ) = ∫ t in Ioc 0 s, f t u := by
  let c := -u
  let A := Ioc (min 0 (c*s)) (max 0 (c*s))
  have e (x : ℝ) : (x,u) ∈ region s ↔ x ∈ A := by
    change ¬ (0 < x ↔ 0 < x + s*u) ↔ _
    rw [show (0 < x + s*u) = (c*s < x) by dsimp [c]; apply propext; constructor <;> intro <;> linarith]
    simp only [A, mem_Ioc, min_lt_iff, max_lt_iff, ← not_lt]
    tauto
  classical
  have ind (x : ℝ) : (region s).indicator (1 : ℝ × ℝ → ℝ) (x,u) = A.indicator 1 x := by
    simp only [Set.indicator, e, Pi.one_apply]
  simp_rw [ind]
  rw [integral_indicator_one measurableSet_Ioc, measureReal_def,
    gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
      (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  change (∫ x in A, φ x) = ∫ t in Ioc 0 s, |u| * φ (c*t)
  dsimp only [A]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hs, ← abs_neg u]
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h, intervalIntegral.mul_integral_comp_mul_left, mul_zero]
    have hc := mul_nonneg h hs
    rw [intervalIntegral.integral_of_le hc, min_eq_left hc, max_eq_right hc]
  · rw [abs_of_nonpos h, neg_mul c, intervalIntegral.mul_integral_comp_mul_left, mul_zero]
    have hc := mul_nonpos_of_nonpos_of_nonneg h hs
    rw [intervalIntegral.integral_of_ge hc, min_eq_right hc, max_eq_left hc, neg_neg]

/-- Probability of different signs for a standard normal and its perturbation
by an independent normal times a nonnegative slope. -/
public theorem sheppard {s : ℝ} (hs : 0 ≤ s) :
    (Measure.prod γ γ).real {p | ¬ (0 < p.1 ↔ 0 < p.1 + s * p.2)}
      = arctan s / π := by
  change (Measure.prod γ γ).real (region s) = _
  have h : MeasurableSet (region s) := by
    unfold region
    measurability
  rw [← integral_indicator_one h, integral_prod_symm _ ((integrable_const _).indicator h)]
  simp_rw [slice hs]
  exact swapped hs


/-! ### Clipping loss -/

@[expose] public def clip (x : ℝ) := min 20 (max (-20) x)

public theorem clip_cont : Continuous clip := by unfold clip; fun_prop
public theorem clip_mono : Monotone clip := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl h)

public theorem clip_abs_le (x : ℝ) : |clip x| ≤ 20 :=
  abs_le.mpr ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩

public theorem clip_pos (x : ℝ) : 0 < clip x ↔ 0 < x := by
  norm_num [clip, lt_min_iff, lt_max_iff]

public theorem clip_zero : clip 0 = 0 := by norm_num [clip]

public theorem sq_clip_le (x y : ℝ) : (clip x - clip y) ^ 2 ≤ (x - y) ^ 2 := by
  rw [sq_le_sq]
  unfold clip
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
  exact (abs_max_sub_max_le_max ..).trans (max_le (by simp) le_rfl)

private lemma clip_neg (x : ℝ) : clip (-x) = - clip x := by
  unfold clip
  grind

private lemma symmetry (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x, g (-x) ∂γ) = ∫ x, g x ∂γ := by
  rw [← integral_map (show AEMeasurable (fun x => -x) γ by fun_prop) hg.aestronglyMeasurable,
    gaussianReal_map_neg, neg_zero]

private lemma centered : (∫ x, clip x ∂γ) = 0 := by
  have h := symmetry clip clip_cont
  simp_rw [clip_neg, integral_neg] at h
  linarith

private lemma clipLp : MemLp clip 2 γ :=
  MemLp.of_bound clip_cont.aestronglyMeasurable _ (Filter.Eventually.of_forall clip_abs_le)

private lemma second : (∫ x, x ^ 2 ∂γ) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa only [sub_zero, NNReal.coe_one] using h

private lemma idLp : MemLp (fun x => x) 2 γ := by
  change MemLp id _ _
  simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2)

private lemma loss_nn (x : ℝ) : 0 ≤ x^2 - clip x ^ 2 := by
  simpa only [clip_zero, sub_zero, sub_nonneg] using sq_clip_le x 0

public theorem clip_upper : (∫ x, clip x ^ 2 ∂γ) < 1 := by
  rw [← second, ← sub_pos, ← integral_sub idLp.integrable_sq clipLp.integrable_sq,
    integral_pos_iff_support_of_nonneg loss_nn
      (idLp.integrable_sq.sub clipLp.integrable_sq)]
  apply pos_iff_ne_zero.mpr
  intro h
  have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  have sub : Ioi 20 ⊆ Function.support fun x => x^2 - clip x ^ 2 := by
    intro x hx
    change 20 < x at hx
    exact sub_ne_zero.mpr (ne_of_gt (sq_lt_sq.mpr
      ((clip_abs_le x).trans_lt (hx.trans_le (le_abs_self _)))))
  simpa using measure_mono_null sub hv

private lemma tail (x : ℝ) : x ^ 2 - clip x ^ 2 ≤ (exp x + exp (-x)) / 1000 := by
  rcases le_total |x| 20 with h | h
  · obtain ⟨lo, hi⟩ := abs_le.mp h
    rw [clip, max_eq_right lo, min_eq_right hi, sub_self]
    positivity
  calc
    _ ≤ |x|^2 := by rw [sq_abs]; exact sub_le_self _ (sq_nonneg _)
    _ ≤ (|x|^9 / ↑(Nat.factorial 9)) / 1000 := by
      rw [show |x|^9 = |x|^2 * |x|^7 by ring]
      norm_num [Nat.factorial]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 7)
        (sq_nonneg x)
      nlinarith
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ((pow_div_factorial_le_exp _ (abs_nonneg x) _).trans ?_)
        (by norm_num)
      rcases abs_choice x with e | e <;> rw [e] <;> linarith [exp_pos x, exp_pos (-x)]

public theorem clip_lower : 0.99 < (∫ x, clip x ^ 2 ∂γ) := by
  have e : (∫ x, exp x ∂γ) = exp (1/2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
  have e' := (symmetry _ continuous_exp).trans e
  have ie : Integrable exp γ := by
    by_contra h
    exact (exp_pos _).ne (e.symm.trans (integral_undef h)).symm
  have ie' : Integrable (fun x => exp (-x)) γ := by
    by_contra h
    exact (exp_pos _).ne (e'.symm.trans (integral_undef h)).symm
  have h : (∫ x, x ^ 2 - clip x ^ 2 ∂γ) ≤ ∫ x, (exp x + exp (-x)) / 1000 ∂γ :=
    integral_mono (idLp.integrable_sq.sub clipLp.integrable_sq)
      ((ie.add ie').div_const _) tail
  rw [integral_sub idLp.integrable_sq clipLp.integrable_sq, second, integral_div,
    integral_add ie ie', e, e'] at h
  have he := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
  norm_num at he
  linarith

/-! ### IID comparison -/

local notation "Γ" => Measure.prod γ γ

private lemma linear_sq {g : ℝ → ℝ} (hg : MemLp g 2 γ) (h : ∫ x, g x ∂γ = 0)
    (a b : ℝ) :
    (∫ p, (a * g p.1 - b * g p.2)^2 ∂Γ) = (a^2 + b^2) * ∫ x, g x ^ 2 ∂γ := by
  have ig := hg.integrable (by norm_num)
  have e (x y : ℝ) : (a*x - b*y)^2 =
      a^2 * x^2 + b^2 * y^2 - (2*a*b) * (x*y) := by ring
  have i := (hg.integrable_sq.comp_fst γ).const_mul (a^2)
  have j := (hg.integrable_sq.comp_snd γ).const_mul (b^2)
  simp_rw [e]
  rw [integral_sub, integral_add i j, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_prod_mul, h, integral_fun_fst (f := fun x => g x ^ 2),
    integral_fun_snd (f := fun x => g x ^ 2)]
  · simp; ring
  · exact i.add j
  · exact (ig.mul_prod ig).const_mul _

public theorem clip_exchange :
    1.98 < ∫ p, (clip p.1 - clip p.2)^2 ∂Γ := by
  have h := linear_sq clipLp centered 1 1
  simp only [one_mul, one_pow] at h
  linarith [clip_lower]

/-- Linear comparison coordinate on standardized Gaussian pairs. -/
@[expose] public noncomputable def landmark (s : ℝ) (p : ℝ × ℝ) :=
  (p.1 + s * p.2) / (1 + s^2)

public theorem landmark_cont (s : ℝ) : Continuous (landmark s) :=
  (continuous_fst.add (continuous_const.mul continuous_snd)).div_const _

public theorem clip_landmark {s : ℝ} (hs : 0 < s) :
    (∫ p, (clip p.1 - clip (landmark s p))^2 ∂Γ) ≤ s^2 / (1+s^2) := by
  have h : (∫ p, (p.1 - landmark s p)^2 ∂Γ) = s^2 / (1+s^2) := by
    have e (p : ℝ × ℝ) :
        p.1 - landmark s p = s^2/(1+s^2)*p.1 - s/(1+s^2)*p.2 := by
      unfold landmark
      field_simp
      ring
    simp_rw [e]
    rw [linear_sq idLp integral_id_gaussianReal, second]
    field_simp
    ring
  rw [← h]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ?_ (Filter.Eventually.of_forall fun _ => sq_clip_le ..)
  by_contra hi
  exact (show s^2 / (1+s^2) ≠ 0 by positivity) (h.symm.trans (integral_undef hi))

public theorem sign_landmark {s : ℝ} (hs : 0 ≤ s) :
    (Γ).real {p | ¬ (0 < p.1 ↔ 0 < landmark s p)} = arctan s / π := by
  simp_rw [landmark, div_pos_iff_of_pos_right (show 0 < 1+s^2 by positivity)]
  exact sheppard hs

local instance : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero

public theorem sign_half : (γ).real (Ioi 0) = 1/2 := by
  have e : (γ).real (Ioi 0) = (γ).real (Iic 0) := by
    have h : Measure.map (fun x => -x) γ = γ := by rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi,
      show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 by ext; simp]
    rw [measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ] at e
  linarith

public theorem sign_exchange :
    (Γ).real {p | ¬ (0 < p.1 ↔ 0 < p.2)} = 1/2 := by
  have e : {p : ℝ × ℝ | ¬ (0 < p.1 ↔ 0 < p.2)} =
      Ioi 0 ×ˢ Iic 0 ∪ Iic 0 ×ˢ Ioi 0 := by
    ext p
    simp only [mem_ofPred, mem_union, mem_prod, mem_Ioi, mem_Iic, ← not_lt]
    tauto
  have rect (a b : Set ℝ) : (Γ).real (a ×ˢ b) = (γ).real a * (γ).real b := by
    simp [measureReal_def]
  rw [e, measureReal_union, rect, rect, ← compl_Ioi,
    measureReal_compl measurableSet_Ioi, sign_half, probReal_univ]
  · norm_num
  · exact disjoint_left.mpr fun p hp hq => (not_lt.mpr (show p.1 ≤ 0 from hq.1)) hp.1
  · exact measurableSet_Iic.prod measurableSet_Ioi

public theorem landmark_null (s : ℝ) :
    (Γ) {p | landmark s p = 0} = 0 := by
  have hm : MeasurableSet {p | landmark s p = 0} :=
    (landmark_cont s).measurable (measurableSet_singleton 0)
  rw [Measure.prod_apply_symm hm]
  have h (y : ℝ) : (fun x => (x,y)) ⁻¹' {p | landmark s p = 0} = {-(s*y)} := by
    ext x
    simp [landmark, div_eq_zero_iff, show 1+s^2 ≠ 0 by positivity, eq_neg_iff_add_eq_zero]
  simp_rw [h, measure_singleton, lintegral_zero]

end OAI.Probability.Langlands.WeightedSep
