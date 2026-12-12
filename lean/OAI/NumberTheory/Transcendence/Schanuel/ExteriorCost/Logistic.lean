module

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Switch

/-!
# A radial law with logistic marginals

A radial density on `ℝ × ℂ` induces a rotation-invariant planar law with standard logistic
coordinate marginals. Integrals of maxima of affine functions give the costs for two and three
sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

namespace Logistic

abbrev Space := ℝ × ℂ

def X : Space → ℝ := Prod.fst
def Y (w : Space) := w.2.re
def plane (w : Space) := loc (X w) (Y w)

def radiusAt (x t : ℝ) := √(x^2+t^2)
def radius (w : Space) := radiusAt (X w) ‖w.2‖

def radial (t : ℝ) :=
  Real.exp (-t) * (1-Real.exp (-t)) / ((1+Real.exp (-t))^3 * (2*π) * t)

def pdf (w : Space) := radial (radius w)

def law : Measure Space := volume.withDensity (fun w => ENNReal.ofReal (pdf w))

lemma radiusAt_nonneg (x t : ℝ) : 0 ≤ radiusAt x t := sqrt_nonneg _

lemma left_le (x t : ℝ) : |x| ≤ radiusAt x t := by
  unfold radiusAt
  rw [le_sqrt (by positivity) (by positivity), sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma right_le (x t : ℝ) : |t| ≤ radiusAt x t := by
  rw [radiusAt, add_comm]
  exact left_le t x

lemma norm_le (w : Space) : ‖w‖ ≤ radius w :=
  max_le (left_le ..) (le_of_abs_le (right_le ..))

lemma radial_nonneg {t} (ht : 0 ≤ t) : 0 ≤ radial t := by
  unfold radial
  have : 0 ≤ 1-Real.exp (-t) := by simpa
  positivity

lemma pdf_nonneg (w) : 0 ≤ pdf w := radial_nonneg (radiusAt_nonneg ..)

lemma radial_le' (t : ℝ) (ht : 0 ≤ t) :
    (1+t)*radial t ≤ Real.exp (-t) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [radial]
  have h : (1+t)*(1-Real.exp (-t)) ≤ 2*t := by
    nlinarith [Real.add_one_le_exp (-t), Real.exp_pos (-t)]
  unfold radial
  rw [← mul_div_assoc, div_le_iff₀ (by positivity),
    mul_left_comm, mul_le_mul_iff_right₀ (by positivity)]
  refine h.trans ?_
  gcongr
  exact (show 2 ≤ 2*π by linarith [two_le_pi]).trans (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by simp [exp_nonneg])))

lemma radial_le (t) (ht : 0 ≤ t) : radial t ≤ rexp (-t) :=
  (le_mul_of_one_le_left (radial_nonneg ht) (show 1 ≤ 1+t by simpa)).trans (radial_le' t ht)

@[fun_prop] lemma continuous_X : Continuous X := continuous_fst
@[fun_prop] lemma continuous_Y : Continuous Y := Complex.continuous_re.comp continuous_snd
@[fun_prop] lemma measurable_pdf : Measurable pdf := by
  unfold pdf radial radius radiusAt
  fun_prop

lemma integral_law (f : Space → ℝ) :
    ∫ w, f w ∂law = ∫ w, pdf w * f w := by
  simpa [law, ENNReal.ofReal, NNReal.smul_def, pdf_nonneg] using
    integral_withDensity_eq_integral_smul (μ := (volume : Measure Space))
      measurable_pdf.real_toNNReal f

lemma int_law (f : Space → ℝ) :
    Integrable f law ↔ Integrable (fun w => pdf w * f w) := by
  simpa [law, ENNReal.ofReal, NNReal.smul_def, pdf_nonneg] using
    integrable_withDensity_iff_integrable_smul (μ := (volume : Measure Space))
      measurable_pdf.real_toNNReal (g := f)

lemma intExpNorm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Nontrivial E] [(volume : Measure E).IsAddHaarMeasure]
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E => rexp (-c * ‖x‖)) := by
  apply (integrable_fun_norm_addHaar volume (f := fun t => rexp (-c*t))).mpr
  generalize Module.finrank ℝ E - 1 = n
  simpa only [rpow_natCast, rpow_one, smul_eq_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (by linarith) zero_lt_one hc)

local instance : (volume : Measure Space).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma intRadius : Integrable (fun w => 1+radius w) law := by
  apply (int_law _).mpr
  apply (intExpNorm Space zero_lt_one).mono'
  · unfold radius radiusAt; fun_prop
  · refine ae_of_all _ fun w => ?_
    have hr : 0 ≤ radius w := radiusAt_nonneg ..
    rw [Real.norm_of_nonneg (mul_nonneg (pdf_nonneg _) (by positivity)), mul_comm, neg_one_mul]
    exact (radial_le' _ hr).trans (Real.exp_le_exp.mpr (neg_le_neg (norm_le _)))

lemma int_one : Integrable (fun _ => (1 : ℝ)) law := by
  apply intRadius.mono' (by fun_prop)
  exact ae_of_all _ fun w => by simp [radius, radiusAt_nonneg]

lemma intX : Integrable X law := by
  apply intRadius.mono' (by fun_prop)
  exact ae_of_all _ fun w =>
    (left_le ..).trans (le_add_of_nonneg_left zero_le_one)

lemma intY : Integrable Y law := by
  apply intRadius.mono' (by fun_prop)
  exact ae_of_all _ fun w =>
    (Complex.abs_re_le_norm _).trans ((le_of_abs_le (right_le ..)).trans
      (le_add_of_nonneg_left zero_le_one))

/-! ### Marginal -/

def density (x : ℝ) := rexp (-x)/(1+rexp (-x))^2

lemma density_pos (x) : 0 < density x := by unfold density; positivity

@[simp] lemma density_neg (x) : density (-x) = density x := by
  unfold density
  rw [exp_neg (-x)]
  field_simp; ring

@[simp] lemma density_abs (x) : density |x| = density x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, density_neg]

lemma density_lim : Tendsto density atTop (𝓝 0) := by
  unfold density
  simpa using! tendsto_exp_neg_atTop_nhds_zero.div
    (((tendsto_exp_neg_atTop_nhds_zero.const_add 1).pow 2)) (by simp)

lemma hasDeriv_density (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt density (-(2*π) * x * radial x) x := by
  unfold density
  have hd := (hasDerivAt_id' x).neg.exp
  convert! hd.div ((hd.const_add 1).pow 2) (by dsimp; positivity) using 1
  unfold radial
  dsimp
  field_simp
  ring

lemma marginal (x : ℝ) : ∫ z : ℂ, pdf (x, z) = density x := by
  change ∫ z : ℂ, radial (radiusAt x ‖z‖) = _
  rw [integral_fun_norm_addHaar volume (fun t => radial (radiusAt x t))]
  have hvol : volume.real (Metric.ball (0 : ℂ) 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [hvol, Complex.finrank_real_complex, nsmul_eq_mul]
  norm_num [smul_eq_mul]
  rw [← mul_assoc, ← integral_const_mul,
    integral_Ioi_of_hasDerivAt_of_nonneg (g := fun t => -density (radiusAt x t)) (l := -0)]
  · simp [radiusAt, sqrt_sq_eq_abs]
  · unfold density radiusAt
    fun_prop (disch := positivity)
  · intro t ht
    change 0 < t at ht
    have hp : radiusAt x t ≠ 0 := by unfold radiusAt; positivity
    have hd : HasDerivAt (radiusAt x) (t / radiusAt x t) t := by
      unfold radiusAt
      convert! (((hasDerivAt_id' t).pow 2).const_add (x^2)).sqrt (by dsimp; positivity) using 1
      simp; field_simp
    convert! ((hasDeriv_density _ hp).comp _ hd).neg using 1
    field_simp
  · rintro t (ht : 0 < t)
    exact mul_nonneg (by positivity) (mul_nonneg ht.le (radial_nonneg (radiusAt_nonneg ..)))
  · exact (density_lim.comp (tendsto_atTop_mono
      (show id ≤ radiusAt x from fun t => le_of_abs_le (right_le x t)) tendsto_id)).neg

lemma integral_X {f : ℝ → ℝ} (hf : Integrable (fun w => f (X w)) law) :
    ∫ w, f (X w) ∂law = ∫ x, density x * f x := by
  rw [integral_law, Measure.volume_eq_prod, integral_prod]
  · simp_rw [X, integral_mul_const, marginal]
  · rw [← Measure.volume_eq_prod, ← int_law]
    exact hf

lemma ae_X_ne (a : ℝ) : ∀ᵐ w ∂law, X w ≠ a := by
  apply (withDensity_absolutelyContinuous ..).ae_le
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x ∂volume, x ≠ a by simp [ae_iff])

def tail (x : ℝ) := rexp (-x)/(1+rexp (-x))

lemma hasDeriv_tail (x : ℝ) : HasDerivAt tail (-density x) x := by
  unfold tail
  have hd := (hasDerivAt_id' x).neg.exp
  convert! hd.div (hd.const_add 1) (by dsimp; positivity) using 1
  unfold density
  dsimp
  ring

lemma tail_lim : Tendsto tail atTop (𝓝 0) := by
  unfold tail
  simpa using! tendsto_exp_neg_atTop_nhds_zero.div
    (tendsto_exp_neg_atTop_nhds_zero.const_add 1) (by simp)

lemma integral_density_upper (a) : ∫ x in Ioi a, density x = tail a := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun x => - tail x)
    (fun x _ => by simpa using! (hasDeriv_tail x).neg) (fun x _ => (density_pos x).le)
    tail_lim.neg]
  simp

lemma integral_density : ∫ x, density x = 1 := by
  rw [show density = fun x => density ‖x‖ by ext; simp]
  rw [integral_fun_norm_addHaar volume density]
  norm_num [Measure.real, Real.volume_ball, integral_density_upper, tail]

instance lawProb : IsProbabilityMeasure law := by
  have h := integral_X (f := fun _ => 1) int_one
  simp [integral_density, Measure.real] at h
  have ht : law univ ≠ ⊤ := by intro he; simp [he] at h
  exact ⟨by rw [← ENNReal.ofReal_toReal ht, h, ENNReal.ofReal_one]⟩

lemma integral_call_x (a : ℝ) :
    ∫ w, max 0 (X w - a) ∂law = Real.log (1+rexp (-a)) := by
  rw [integral_X (f := fun x => max 0 (x-a)) ((integrable_const _).sup
    (intX.sub (integrable_const _)))]
  have he (x : ℝ) : density x * max 0 (x-a) =
      (Ioi a).indicator (fun x => density x * (x-a)) x := by
    by_cases h : a < x
    · simp [h,max_eq_right (sub_nonneg.mpr h.le)]
    · simp [h,max_eq_left (sub_nonpos.mpr (not_lt.mp h))]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_nonneg'
      (g := fun x => -(x-a)*tail x - Real.log (1+rexp (-x))) (l := 0)]
  · simp
  · intro x _
    convert! (((hasDerivAt_id' x).sub_const a).neg.mul (hasDeriv_tail x)).sub
      ((((hasDerivAt_id' x).neg.exp).const_add 1).log (by dsimp; positivity)) using 1
    unfold tail
    dsimp
    ring
  · exact fun x hx => mul_nonneg (density_pos x).le (sub_nonneg.mpr (le_of_lt hx))
  · have hu : Tendsto (fun x => x * tail x) atTop (𝓝 0) := by
      unfold tail
      simp_rw [← mul_div_assoc]
      simpa using! (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).div
        (tendsto_exp_neg_atTop_nhds_zero.const_add 1) (by simp)
    simp_rw [neg_mul, sub_mul]
    simpa using! ((hu.sub (tail_lim.const_mul a)).neg.sub
      ((tendsto_exp_neg_atTop_nhds_zero.const_add 1).log (by simp)))

/-! ### Reflection -/

lemma integral_involution (e : Space →ₗ[ℝ] Space) (he : Function.Involutive e)
    (hr : ∀ w, radius (e w) = radius w) (f : Space → ℝ) :
    ∫ w, f (e w) ∂law = ∫ w, f w ∂law := by
  rw [integral_law, integral_law]
  have he2 : e.det ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, show e.comp e = LinearMap.id from LinearMap.ext he,
      LinearMap.det_id]
  have ha : |e.det| = 1 := by rw [← sqrt_sq_eq_abs, he2, sqrt_one]
  have hm : volume.map e = volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by intro h; simp [h] at ha)]
    simp [ha]
  conv_rhs =>
    rw [← hm,
      (e.continuous_of_finiteDimensional.measurableEmbedding he.injective).integral_map]
  simp [pdf, hr]

def reflect (a b : ℝ) : Space →ₗ[ℝ] Space where
  toFun w := (a * w.1 + b * w.2.re, ⟨b * w.1 - a * w.2.re, w.2.im⟩)
  map_add' := by intros; refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> ring
  map_smul' := by intros; refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> ring

lemma integral_reflect {a b : ℝ} (h : a^2+b^2=1) (f : Space → ℝ) :
    ∫ w, f (reflect a b w) ∂law = ∫ w, f w ∂law := by
  apply integral_involution
  · intro w; refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [reflect]
    · linear_combination w.1 * h
    · linear_combination w.2.re * h
  · intro w
    simp [radius, radiusAt, X, reflect, Complex.sq_norm, Complex.normSq_apply]
    congr 1
    linear_combination (w.1^2+w.2.re^2)*h

lemma integral_flip (f : ℝ → ℝ → ℝ) :
    ∫ w, f (-X w) (Y w) ∂law = ∫ w, f (X w) (Y w) ∂law := by
  rw [← integral_reflect (a := -1) (b := 0) (by norm_num) (fun w => f (X w) (Y w))]
  simp [X,Y,reflect]

lemma integral_orient (side : Side) (f : ℝ → ℝ → ℝ) :
    ∫ w, f (side.sign * X w) (Y w) ∂law = ∫ w, f (X w) (Y w) ∂law := by
  cases side <;> simp [integral_flip]

lemma integralX : ∫ w, X w ∂law = 0 := by
  have h := integral_flip (fun x _ => x)
  rw [integral_neg] at h
  linarith

lemma integralY : ∫ w, Y w ∂law = 0 := by
  simpa [reflect, X, Y] using
    (integral_reflect (a := 0) (b := 1) (by norm_num) X).trans integralX

lemma integral_plane (p : Plane) (f : ℝ → ℝ) :
    ∫ w, f ⟪plane w,p⟫ ∂law = ∫ w, f (‖p‖ * X w) ∂law := by
  by_cases hp : p = 0
  · simp [hp]
  have h0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have h : (p 0 / ‖p‖)^2 + (p 1 / ‖p‖)^2 = 1 := by
    field_simp
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [← integral_reflect h (fun w => f (‖p‖ * X w))]
  congr 1; ext w; congr 1
  simp [plane, inner_loc, X, Y, reflect]
  field_simp

lemma call_h {h : ℝ} (hh : 0 < h) (b : ℝ) :
    ∫ w, max 0 (h*X w+b) ∂law = h * Real.log (1+rexp (b/h)) := by
  have := integral_call_x (-b/h)
  rw [neg_div, neg_neg] at this
  rw [← this, ← integral_const_mul]
  congr 1; ext w
  rw [mul_max_of_nonneg _ _ hh.le, mul_zero, sub_neg_eq_add, mul_add, mul_div_cancel₀ _ hh.ne']

lemma call_plane {p : Plane} (hp : p ≠ 0) (b : ℝ) :
    ∫ w, max 0 (⟪plane w,p⟫+b) ∂law =
      ‖p‖ * Real.log (1+rexp (b/‖p‖)) := by
  rw [integral_plane p (fun t => max 0 (t+b)), call_h (norm_pos_iff.mpr hp)]

lemma baseline {h : ℝ} (hh : 0 < h) (a : ℝ) :
    ∫ w, max (-h*X w) (-h*a) ∂law = h * Real.log (1+rexp (-a)) := by
  have e (w) : max (-h*X w) (-h*a) = -h*X w + max 0 (h*X w + h*(-a)) := by
    rw [add_max, add_zero]
    congr 1; ring
  simp_rw [e]
  have hi : Integrable (fun w => max 0 (h*X w + h*(-a))) law := (integrable_const _).sup
    ((intX.const_mul _).add (integrable_const _))
  rw [integral_add (intX.const_mul _) hi,
    integral_const_mul, integralX, call_h hh, mul_zero, zero_add,
    mul_div_cancel_left₀ _ hh.ne']

/-! ### Trident increment -/

def increment (a : ℝ) (m : Space → ℝ) := ∫ w in {w | a < X w}, m w ∂law

lemma tendsto_increment (a : ℝ) {m : Space → ℝ} (hm : Integrable m law) :
    Tendsto (fun h =>
      (∫ w, max (-h*X w) (-h*a + m w) ∂law) - h * Real.log (1+rexp (-a)))
      atTop (𝓝 (increment a m)) := by
  let δ := fun h w => max (-h*X w) (-h*a + m w) - max (-h*X w) (-h*a)
  have il (h) : Integrable (fun w => max (-h*X w) (-h*a + m w)) law :=
    (intX.const_mul _).sup ((integrable_const _).add hm)
  have ir (h) : Integrable (fun w => max (-h*X w) (-h*a)) law :=
    (intX.const_mul _).sup (integrable_const _)
  suffices Tendsto (fun h => ∫ w, δ h w ∂law) atTop (𝓝 (increment a m)) by
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    simp only [δ, integral_sub (il _) (ir _), baseline hh]
  have meas : MeasurableSet {w | a < X w} := measurableSet_lt measurable_const continuous_X.measurable
  rw [increment, ← integral_indicator meas]
  refine tendsto_integral_filter_of_dominated_convergence (fun w => |m w|)
    (Eventually.of_forall fun h => ((il h).sub (ir h)).aestronglyMeasurable)
    ?_ hm.abs ?_
  · refine Eventually.of_forall fun h => ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs]
    exact (abs_max_sub_max_le_max ..).trans (by simp)
  · filter_upwards [ae_X_ne a] with w hw
    apply tendsto_nhds_of_eventually_eq
    rcases hw.lt_or_gt with hw|hw
    · rw [indicator_of_notMem (show w ∉ _ from hw.not_gt)]
      have ht : Tendsto (fun h => h*(a-X w)) atTop atTop :=
        tendsto_id.atTop_mul_const (by linarith)
      filter_upwards [ht.eventually (eventually_ge_atTop (m w)), ht.eventually (eventually_ge_atTop 0)]
        with h hi hj
      unfold δ
      rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self]
    · rw [indicator_of_mem (show w ∈ _ from hw)]
      have ht : Tendsto (fun h => h*(X w-a)) atTop atTop :=
        tendsto_id.atTop_mul_const (by linarith)
      filter_upwards [ht.eventually (eventually_ge_atTop (-m w)), ht.eventually (eventually_ge_atTop 0)]
        with h hi hj
      unfold δ
      rw [max_eq_right (by linarith), max_eq_right (by linarith), add_sub_cancel_left]

lemma increment_const (a b : ℝ) :
    increment a (fun _ => b) = tail a * b := by
  have meas : MeasurableSet {w | a < X w} := measurableSet_lt measurable_const continuous_X.measurable
  rw [increment, ← integral_indicator meas]
  have h := integral_X (f := (Ioi a).indicator (fun _ => b)) ((integrable_const b).indicator meas)
  simp_rw [← indicator_mul_right] at h
  rw [integral_indicator measurableSet_Ioi, integral_mul_const, integral_density_upper] at h
  exact h

lemma incrementY (a) : increment a Y = 0 := by
  have meas : MeasurableSet {w | a < X w} := measurableSet_lt measurable_const continuous_X.measurable
  rw [increment, ← integral_indicator meas]
  let f := {w | a < X w}.indicator Y
  have h := integral_reflect (a := 1) (b := 0) (by norm_num) f
  have e (w) : f (reflect 1 0 w) = -f w := by
    simp [f, indicator, X, Y, reflect]
    split <;> simp
  simp_rw [e, integral_neg] at h
  change ∫ w, f w ∂law = 0
  linarith

def put (v s : ℝ) (w : Space) := max 0 (v*Y w - s)

lemma intPut (v s : ℝ) : Integrable (put v s) law :=
  (integrable_const _).sup ((intY.const_mul _).sub (integrable_const _))

def test (t u s b : ℝ) (w : Space) := t*Y w + put (u-t) s w + b

lemma intTest (t u s b : ℝ) : Integrable (test t u s b) law :=
  ((intY.const_mul _).add (intPut ..)).add (integrable_const _)

lemma incrementTest (a t u s b : ℝ) :
    increment a (test t u s b) = increment a (put (u-t) s) + tail a * b := by
  have i : Integrable (fun w => t*Y w + put (u-t) s w) law :=
    (intY.const_mul _).add (intPut ..)
  rw [← increment_const]
  unfold increment test
  rw [integral_add i.integrableOn (integrable_const _),
    integral_add (intY.const_mul _).integrableOn (intPut ..).integrableOn, integral_const_mul,
    show ∫ w in {w | a < X w}, Y w ∂law = 0 from incrementY _, mul_zero, zero_add]

/-- Logistic excess over the baseline. -/
def excess (t u s h a b : ℝ) :=
  (∫ w, max (-h*X w) (-h*a+test t u s b w) ∂law) - h * Real.log (1+rexp (-a))

lemma tendsto_excess (t u s a b : ℝ) :
    Tendsto (fun h => excess t u s h a b) atTop
      (𝓝 (increment a (put (u-t) s) + tail a * b)) := by
  rw [← incrementTest]
  exact tendsto_increment _ (intTest ..)

/-! ### Tap estimate -/

def gain (d h a : ℝ) (w : Space) :=
  max 0 (d*Y w - a*|d| - h/2*|X w|)

lemma intGain (d h a : ℝ) : Integrable (gain d h a) law :=
  (integrable_const _).sup (((intY.const_mul _).sub (integrable_const _)).sub
    (intX.abs.const_mul _))

lemma gain_bound {d : ℝ} (hd : d ≠ 0) (h a : ℝ) (w : Space) :
    pdf w * gain d h a w ≤ (2*|d| * rexp (-a/2)) *
      (rexp (-(h/(4*|d|))*‖w.1‖) * rexp (-(1/2)*‖w.2‖)) := by
  have g : gain d h a w ≤ 2*|d| *
      rexp (‖w.2‖/2 - a/2 - h/(4*|d|)*|X w|) := by
    apply max_le (by positivity)
    calc
      _ ≤ |d| * ‖w.2‖ - a*|d| - h/2*|X w| := by
        gcongr ?_ - _ - _
        exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact Complex.abs_re_le_norm _)
      _ = 2*|d| * (‖w.2‖/2 - a/2 - h/(4*|d|)*|X w|) := by
        field_simp; ring
      _ ≤ _ := by gcongr; exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have p : pdf w ≤ rexp (-‖w.2‖) :=
    (radial_le _ (radiusAt_nonneg ..)).trans
      (exp_le_exp.mpr (neg_le_neg (le_of_abs_le (right_le ..))))
  refine (mul_le_mul p g (le_max_left ..) (exp_nonneg _)).trans ?_
  apply le_of_eq
  rw [mul_left_comm, mul_assoc _ (rexp (-a/2))]
  simp only [← exp_add, Real.norm_eq_abs, X]
  ring_nf

def volumeCost := ∫ z : ℂ, rexp (-(1/2)*‖z‖)

lemma cost_nonneg : 0 ≤ volumeCost := integral_nonneg (fun _ => exp_nonneg _)

lemma gain_le (d a : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ w, gain d h a w ∂law ≤ (16 * volumeCost) * d^2 / h * rexp (-a/2) := by
  by_cases hd : d = 0
  · subst d
    have e (w) : gain 0 h a w = 0 := by
      simp [gain]
      positivity
    simp [e]
  rw [integral_law]
  have hb : 0 < h/(4*|d|) := by positivity
  have hx : ∀ b : ℝ, 0 < b → ∫ x : ℝ, rexp (-b*‖x‖) = 2/b := by
    intro b hb
    rw [integral_fun_norm_addHaar volume (fun t => rexp (-b*t))]
    simp [Measure.real, Real.volume_ball, -neg_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hb)]
    ring
  refine (integral_mono ((int_law _).mp (intGain ..))
    (((intExpNorm ℝ hb).mul_prod (intExpNorm ℂ (show 0 < 1/2 by norm_num))).const_mul
      (2*|d| * rexp (-a/2))) (gain_bound hd h a)).trans ?_
  apply le_of_eq
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul
    (fun x : ℝ => rexp (-(h/(4*|d|))*‖x‖)) (fun z : ℂ => rexp (-(1/2)*‖z‖)), hx _ hb]
  rw [← sq_abs]
  unfold volumeCost
  field_simp; ring

end Logistic

/-! ### Expected support of a configuration -/

abbrev Pos := Plane × ℝ

open Logistic

def pay (p : Pos) (w : Space) := ⟪plane w,p.1⟫ + p.2

lemma pay_loc (x y s : ℝ) (w : Space) :
    pay (loc x y,s) w = x*X w + y*Y w + s := by
  simp [pay, mul_comm, inner_loc, plane]

lemma intPay (p : Pos) : Integrable (pay p) law := by
  unfold pay plane
  simp_rw [inner_loc]
  exact ((intX.mul_const _).add (intY.mul_const _)).add (integrable_const _)

lemma integralPay (p : Pos) : ∫ w, pay p w ∂law = p.2 := by
  unfold pay plane
  simp_rw [inner_loc]
  have i : Integrable (fun w => X w*p.1 0 + Y w*p.1 1) law :=
    (intX.mul_const _).add (intY.mul_const _)
  rw [integral_add i (integrable_const _), integral_add (intX.mul_const _) (intY.mul_const _),
    integral_mul_const, integral_mul_const, integralX, integralY]
  simp

def duo (p : Pos) := ∫ w, max 0 (pay p w) ∂law

lemma duo_zero (s : ℝ) : duo (0,s) = max 0 s := by simp [duo,pay]

lemma duo_nz {x : Plane} (hx : x ≠ 0) (s : ℝ) :
    duo (x,s) = ‖x‖ * Real.log (1+rexp (s/‖x‖)) :=
  call_plane hx _

def trio (p q r : Pos) :=
  ∫ w, max (pay r w) (max (pay p w) (pay q w)) ∂law

lemma trio_hub (side : Side) (h t u s a b : ℝ) :
    trio (wall t,-h*a+b) (wall u,-s+(-h*a+b)) (side.hub h,0)
      = excess t u s h a b + h * Real.log (1+rexp (-a)) := by
  rw [excess, sub_add_cancel]
  let f := fun x y : ℝ =>
    max (-h*x) (max (t*y+(-h*a+b)) (u*y+(-s+(-h*a+b))))
  calc
    _ = ∫ w, f (side.flip.sign * X w) (Y w) ∂law := by
      simp only [trio, Side.hub, wall, pay_loc, zero_mul, zero_add, add_zero,
        f, Side.sign_flip, neg_mul, mul_neg, neg_neg]
      simp_rw [mul_comm side.sign h, mul_assoc]
    _ = _ := by
      rw [integral_orient]
      congr 1; ext w
      unfold f test put
      rw [add_max, ← max_add_add_right, add_max]
      ring_nf

lemma trio_tap_id (h t u a x y : ℝ) (hh : 0 < h) :
    max (h*x+t*y)
      (max (t*y) (h/2*x+u*y-(a*|t-u|))) =
    (t*y + max 0 (h*x)) +
    max 0 ((u-t)*y - a*|t-u| - h/2*|x|) := by
  rw [add_max, add_zero, ← max_assoc]
  have e : max 0 (h*x) = h/2*x + h/2*|x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx, max_eq_right (by positivity)]; ring
    · rw [abs_of_nonpos hx, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hh.le hx)]; ring
  congr 1
  · rw [add_max, add_zero, max_comm, add_comm (h*x)]
  · rw [e]
    ring

lemma trio_tap (side : Side) (h t u a : ℝ) (hh : 0 < h) :
    trio (wall t,0) (loc (side.sign*h/2) u,-(a*|t-u|)) (loc (side.sign*h) t,0)
    ≤ h * Real.log 2 + (16*volumeCost) * (t-u)^2 / h * rexp (-a/2) := by
  let f := fun x y : ℝ =>
    max (h*x+t*y) (max (t*y) (h/2*x+u*y-(a*|t-u|)))
  calc
    _ = ∫ w, f (side.sign * X w) (Y w) ∂law := by
      simp only [trio, wall, pay_loc, zero_mul, zero_add, add_zero, f]
      congr 1; ext w; ring_nf
    _ = ∫ w, t*Y w + max 0 (h*X w) + gain (u-t) h a w ∂law := by
      rw [integral_orient]
      simp only [gain, abs_sub_comm u t, f, trio_tap_id _ _ _ _ _ _ hh]
    _ ≤ _ := by
      have i : Integrable (fun w => max 0 (h*X w)) law :=
        (integrable_const _).sup (intX.const_mul _)
      have i' : Integrable (fun w => t*Y w + max 0 (h*X w)) law :=
        (intY.const_mul _).add i
      have e := call_h hh 0
      norm_num at e
      rw [integral_add i' (intGain ..), integral_add (intY.const_mul _) i, e,
        integral_const_mul, integralY, mul_zero, zero_add, sub_sq_comm t u]
      gcongr
      exact gain_le _ _ hh

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost
