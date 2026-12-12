module

public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Meridian length and curvature of the cigar

The meridians of the new fillings have unbounded length. Stretching an
intermediate annulus supplies the necessary radial distance. In arclength
coordinates the meridian profile is the integral of a decreasing cutoff.
Concavity gives nonnegative Gaussian curvature, which is positive somewhere.
-/

namespace OAI

noncomputable section

namespace Yamabe.Surgery.Drilling.CigarProfile

open Yamabe.TorusCap DiskBundle

open Real Set
open scoped ContDiff

private theorem ramp_exists :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x, x ≤ 9 / 10 → F x = x) ∧ (∀ x, 1 ≤ x → F x = F 1) ∧
      Monotone F ∧ Antitone (deriv F) ∧ F 1 ≤ 1 := by
  let f := fun x ↦ smoothTransition (10 * (1 - x))
  let F := fun x ↦ ∫ y in (0 : ℝ)..x, f y
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hc := hf.continuous
  have dif (x) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      (hc.stronglyMeasurableAtFilter ..) hc.continuousAt
  have der : deriv F = f := funext fun x ↦ (dif x).deriv
  have sub (x y) : F x - F y = ∫ t in y..x, f t :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable ..)
      (hc.intervalIntegrable ..)
  refine ⟨F, contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (dif x).differentiableAt, der.symm ▸ hf⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h : EqOn f (fun _ ↦ 1) (uIcc 0 x) := by
      intro y hy
      have : y ≤ 9 / 10 := hy.2.trans (max_le (by norm_num) hx)
      exact smoothTransition.one_of_one_le (by linarith)
    unfold F
    rw [intervalIntegral.integral_congr h]
    simp
  · intro x hx
    have h : EqOn f (fun _ ↦ 0) (uIcc 1 x) := by
      rw [uIcc_of_le hx]
      intro y hy
      exact smoothTransition.zero_of_nonpos (by linarith [hy.1])
    rw [← sub_eq_zero, sub, intervalIntegral.integral_congr h]
    simp
  · intro x y hxy
    rw [← sub_nonneg, sub]
    exact intervalIntegral.integral_nonneg hxy (fun _ _ ↦ smoothTransition.nonneg _)
  · rw [der]
    intro x y hxy
    exact smoothTransition.monotone (by linarith)
  · calc
      F 1 ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..) (fun _ _ ↦ smoothTransition.le_one _)
      _ = 1 := by simp

open Filter Topology Yamabe.TorusCap.DiskBundle.MeridianAlignment

/-! ## Radial arclength

For new fillings, the meridian length L is unbounded and the fixed
radial distance would be insufficient. Grow extra distance L at
intermediate radii. -/

private def arclength : Slope → ℝ → ℝ
  | .old => id
  | .new k => stretchedRadius k

private theorem radialStep_spec : RadialStep radialStep := by
  apply Classical.epsilon_spec
  refine ⟨fun r => smoothTransition (4 * r - 1), by fun_prop, ?_, ?_, ?_⟩
  · intro r h
    exact smoothTransition.zero_of_nonpos (by linarith)
  · intro r h
    exact smoothTransition.one_of_one_le (by linarith)
  · intro x y h
    exact smoothTransition.monotone (by linarith)

variable (p : Slope)

private theorem contDiff_arclength : ContDiff ℝ ∞ (arclength p) := by
  cases p with
  | old => exact contDiff_id
  | new k => exact contDiff_id.add (contDiff_const.mul radialStep_spec.smooth)

private theorem deriv_arclength : deriv (arclength p) = cigarSpeed p := by
  cases p
  · ext; simp [arclength, cigarSpeed]
  · rfl

private theorem arclength_eq_self {r : ℝ} (hr : r < 1 / 4) : arclength p r = r := by
  cases p
  · rfl
  · simp [arclength, stretchedRadius, radialStep_spec.small hr]

private theorem strictMono_arclength : StrictMono (arclength p) := by
  cases p
  · exact strictMono_id
  · intro x y h
    exact add_lt_add_of_lt_of_le h
      (mul_le_mul_of_nonneg_left (radialStep_spec.mono h.le) (lenMer_pos _).le)

private theorem meridianLength_le_arclength_scaled {r : ℝ} (hr : 3 / 5 ≤ r) : meridianLength p *
    (3 / 5) ≤ arclength p r := by
  cases p with
  | old => simpa [arclength, meridianLength]
  | new k =>
    simp only [arclength, stretchedRadius, radialStep_spec.large (show 1 / 2 < r by linarith)]
    linarith [lenMer_pos (.new k)]

public theorem speed_smooth : ContDiff ℝ ∞ (cigarSpeed p) := by
  rw [← deriv_arclength]
  exact (contDiff_infty_iff_deriv.mp (contDiff_arclength p)).2

public theorem speed_pos (r : ℝ) : 0 < cigarSpeed p r := by
  cases p with
  | old => exact one_pos
  | new k =>
    have h : HasDerivAt (stretchedRadius k)
        (1 + meridianLength (.new k) * deriv radialStep r) r :=
      (hasDerivAt_id' r).add
        ((radialStep_spec.smooth.differentiable (by simp) r).hasDerivAt.const_mul _)
    rw [cigarSpeed, h.deriv]
    exact add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (lenMer_pos _).le radialStep_spec.mono.deriv_nonneg)

public theorem speed_eq_one_near_zero {r : ℝ} (hr : r ≤ 1 / 100) : cigarSpeed p r = 1 := by
  have h : arclength p =ᶠ[𝓝 r] id :=
    (eventually_lt_nhds (show r < 1 / 4 by linarith)).mono (fun _ hx => arclength_eq_self p hx)
  rw [← deriv_arclength, h.deriv_eq]
  simp

public theorem speed_eq_one_on_collar {r : ℝ} (hr : 3 / 5 ≤ r) : cigarSpeed p r = 1 := by
  cases p with
  | old => rfl
  | new k =>
    have h : stretchedRadius k =ᶠ[𝓝 r] fun x => x + meridianLength (.new k) := by
      filter_upwards [lt_mem_nhds (show 1 / 2 < r by linarith)] with x hx
      simp [stretchedRadius, radialStep_spec.large hx]
    rw [cigarSpeed, h.deriv_eq]
    simp

/-! ## Meridian length profile -/

public theorem profile_spec : Profile p (profile p) := by
  apply Classical.epsilon_spec
  obtain ⟨F, hF, small, large, mono, anti, upper⟩ := ramp_exists
  have lower : 9 / 10 ≤ F 1 := (small _ le_rfl).symm.trans_le (mono (by norm_num))
  have hF1 : 0 < F 1 := by linarith only [lower]
  let a := meridianLength p / (2 * π * F 1)
  have den : 0 < 2 * π * F 1 := by positivity
  have hlo : 1 / 8 ≤ a := by
    apply (le_div_iff₀ den).mpr
    have : 2 * π * F 1 ≤ 2 * 4 * 1 := by gcongr; exact pi_le_four
    linarith only [this, one_le_lenMer p]
  have hhi : a ≤ meridianLength p * (3 / 5) := by
    apply (div_le_iff₀ den).mpr
    have : 2 * 2 * (9 / 10) ≤ 2 * π * F 1 := by gcongr; exact two_le_pi
    rw [mul_assoc]
    exact le_mul_of_one_le_right (lenMer_pos p).le (by linarith only [this])
  have ha : 0 < a := by linarith only [hlo]
  let G := fun x ↦ 2 * π * a * F (arclength p x / a)
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · have := contDiff_arclength p
    unfold G
    fun_prop
  · intro x hx
    unfold G
    rw [arclength_eq_self p (by linarith only [hx])]
    rw [small _ ((div_le_iff₀ ha).mpr (by linarith only [hx, hlo]))]
    field_simp
  · intro x hx
    unfold G
    rw [large _ ((le_div_iff₀ ha).mpr (by rw [one_mul]; exact hhi.trans (meridianLength_le_arclength_scaled p hx)))]
    unfold a
    field_simp
  · intro x hx
    have hR : 0 < arclength p x := (arclength_eq_self p (by norm_num)).symm.trans_lt (strictMono_arclength p hx)
    have : 0 < F (arclength p x / a) := by
      rcases le_total (arclength p x / a) (9 / 10) with h | h
      · rw [small _ h]; positivity
      · exact lt_of_lt_of_le (by rw [small _ le_rfl]; norm_num) (mono h)
    exact mul_pos (by positivity) this
  · have der (x) : deriv G x / cigarSpeed p x = 2 * π * deriv F (arclength p x / a) := by
      have d : deriv G x =
          2 * π * a * (deriv F (arclength p x / a) * (deriv (arclength p) x / a)) :=
        (((hF.differentiable (by simp) _).hasDerivAt.comp x
          (((contDiff_arclength p).differentiable (by simp) x).hasDerivAt.div_const a)).const_mul _).deriv
      rw [d, deriv_arclength]
      have := speed_pos p x
      field_simp
    intro x y hxy
    dsimp only
    rw [der, der]
    exact mul_le_mul_of_nonneg_left
      (anti (div_le_div_of_nonneg_right ((strictMono_arclength p).monotone hxy) ha.le))
      (by positivity)

/-! ## Slope and Gauss curvature -/

public theorem deriv_profile (r : ℝ) :
    deriv (profile p) r = cigarSpeed p r * profileSlope p r := by
  have := speed_pos p r
  unfold profileSlope
  field_simp

public theorem slope_smooth : ContDiff ℝ ∞ (profileSlope p) :=
  (contDiff_infty_iff_deriv.mp (profile_spec p).smooth).2.div
    (speed_smooth p) (fun r => (speed_pos p r).ne')

public theorem slope_eq_two_pi_near_zero {r : ℝ} (hr : r < 1 / 100) : profileSlope p r = 2 * π := by
  have h : profile p =ᶠ[𝓝 r] fun x ↦ 2 * π * x :=
    (eventually_le_nhds hr).mono (fun _ hx ↦ (profile_spec p).small hx)
  rw [profileSlope, h.deriv_eq, speed_eq_one_near_zero p hr.le]
  simp

public theorem slope_eq_zero_on_collar {r : ℝ} (hr : 3 / 5 < r) : profileSlope p r = 0 := by
  have h : profile p =ᶠ[𝓝 r] fun _ ↦ meridianLength p :=
    (eventually_ge_nhds hr).mono (fun _ hx ↦ (profile_spec p).large hx)
  rw [profileSlope, h.deriv_eq]
  simp

private theorem deriv_slope_eq_zero_near_zero {r : ℝ} (hr : r < 1 / 100) :
    deriv (profileSlope p) r = 0 := by
  have h : profileSlope p =ᶠ[𝓝 r] fun _ ↦ 2 * π := by
    filter_upwards [gt_mem_nhds hr] with x hx using slope_eq_two_pi_near_zero p hx
  rw [h.deriv_eq]
  simp

public theorem gauss_small {r : ℝ} (hr : r < 1 / 100) : gauss p r = 0 := by
  simp [gauss, deriv_slope_eq_zero_near_zero p hr]

public theorem gauss_large {r : ℝ} (hr : 3 / 5 < r) : gauss p r = 0 := by
  have h : profileSlope p =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [lt_mem_nhds hr] with x hx using slope_eq_zero_on_collar p hx
  rw [gauss, h.deriv_eq]
  simp

private theorem speed_mul_profile_pos {r : ℝ} (hr : 0 < r) : 0 < cigarSpeed p r * profile p r :=
  mul_pos (speed_pos p r) ((profile_spec p).pos hr)

public theorem gauss_nonneg (r : ℝ) : 0 ≤ gauss p r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [gauss_small p (by linarith)]
  exact div_nonneg (neg_nonneg.mpr (profile_spec p).concave.deriv_nonpos)
    (speed_mul_profile_pos p hr).le

public theorem deriv_slope (r : ℝ) :
    deriv (profileSlope p) r = -gauss p r * (cigarSpeed p r * profile p r) := by
  rcases le_or_gt r 0 with hr | hr
  · have h : r < 1 / 100 := by linarith
    rw [deriv_slope_eq_zero_near_zero p h, gauss_small p h, neg_zero, zero_mul]
  rw [gauss, neg_div, neg_neg, div_mul_cancel₀ _ (speed_mul_profile_pos p hr).ne']

public theorem gauss_pos : ∃ r ∈ Ioo (0 : ℝ) (3 / 4), 0 < gauss p r := by
  obtain ⟨r, hr, h⟩ := exists_deriv_eq_slope _ (show (0 : ℝ) < 3 / 4 by norm_num)
    (slope_smooth p).continuous.continuousOn
    ((slope_smooth p).differentiable (by simp)).differentiableOn
  rw [slope_eq_zero_on_collar p (by norm_num), slope_eq_two_pi_near_zero p (by norm_num)] at h
  refine ⟨r, hr, div_pos ?_ (speed_mul_profile_pos p hr.1)⟩
  rw [h, zero_sub, neg_div, neg_neg, sub_zero]
  positivity

public theorem continuous_gauss : Continuous (gauss p) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases le_or_gt r 0 with hr | hr
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [gt_mem_nhds (show r < 1 / 100 by linarith)] with x hx using
      (gauss_small p hx).symm
  have h := (contDiff_infty_iff_deriv.mp (slope_smooth p)).2.continuous
  exact h.continuousAt.neg.div
    ((speed_smooth p).mul (profile_spec p).smooth).continuous.continuousAt
    (speed_mul_profile_pos p hr).ne'

end Yamabe.Surgery.Drilling.CigarProfile

end

end OAI
