module

public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace OAI

/-!
# The cigar radius profile

Integrate a smooth decreasing cutoff, scaling horizontally and vertically
to set both center slope and final meridian length.
-/

set_option autoImplicit false

noncomputable section

namespace Yamabe.Surgery.Drilling.CigarProfile

open Yamabe.TorusCap DiskBundle

open Real Set
open scoped ContDiff

private theorem ramp_exists :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x, x ≤ 9/10 → F x = x) ∧ (∀ x, 1 ≤ x → F x = F 1) ∧
      Monotone F ∧ Antitone (deriv F) ∧ F 1 ≤ 1 := by
  let f := fun x ↦ smoothTransition (10*(1-x))
  let F := fun x ↦ ∫ y in (0:ℝ)..x, f y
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
      have : y ≤ 9/10 := hy.2.trans (max_le (by norm_num) hx)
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
      F 1 ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..) (fun _ _ ↦ smoothTransition.le_one _)
      _ = 1 := by simp

public theorem profile_spec (p : Slope) : Profile p (profile p) := by
  apply Classical.epsilon_spec
  obtain ⟨F,hF,small,large,mono,anti,upper⟩ := ramp_exists
  have lower : 9/10 ≤ F 1 := (small _ le_rfl).symm.trans_le (mono (by norm_num))
  have hF1 : 0 < F 1 := by linarith only [lower]
  have hm : meridianLength p ∈ Icc 1 2 := by
    cases p <;> constructor <;> norm_num [meridianLength, Real.sqrt_le_iff, Real.le_sqrt]
  let a := meridianLength p / (2 * π * F 1)
  have den : 0 < 2 * π * F 1 := by positivity
  have hlo : 1/8 ≤ a := by
    apply (le_div_iff₀ den).mpr
    have : 2 * π * F 1 ≤ 2 * 4 * 1 := by gcongr; exact pi_le_four
    linarith only [this, hm.1]
  have hhi : a ≤ 3/5 := by
    apply (div_le_iff₀ den).mpr
    have : 2 * 2 * (9/10) ≤ 2 * π * F 1 := by gcongr; exact two_le_pi
    linarith only [this, hm.2]
  have ha : 0 < a := by linarith only [hlo]
  let G := fun x ↦ 2 * π * a * F (x/a)
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · unfold G; fun_prop
  · intro x hx
    unfold G
    rw [small _ ((div_le_iff₀ ha).mpr (by linarith only [hx,hlo]))]
    field_simp
  · intro x hx
    unfold G
    rw [large _ ((le_div_iff₀ ha).mpr (by linarith only [hx,hhi]))]
    unfold a
    field_simp
  · intro x hx
    have : 0 < F (x/a) := by
      rcases le_total (x/a) (9/10) with h|h
      · rw [small _ h]; positivity
      · exact lt_of_lt_of_le (by rw [small _ le_rfl]; norm_num) (mono h)
    exact mul_pos (by positivity) this
  · have der (x) :
          deriv G x = 2 * π * a * (deriv F (x/a) * (1/a)) :=
      (((hF.differentiable (by simp) _).hasDerivAt.comp x
        ((hasDerivAt_id' x).div_const a)).const_mul _).deriv
    intro x y hxy
    rw [der, der]
    gcongr
    exact anti (by gcongr)

open Filter Topology

public theorem lenMer_pos (p : Slope) : 0 < meridianLength p := by
  cases p <;> unfold meridianLength <;> positivity

public theorem lenU_pos (p : Slope) : 0 < firstLongitudeLength p := by
  cases p <;> unfold firstLongitudeLength <;> positivity

public theorem lenV_pos : 0 < secondLongitudeLength := by unfold secondLongitudeLength; positivity

variable (p : Slope)

public theorem deriv_small {r : ℝ} (hr : r < 1/100) : deriv (profile p) r = 2 * π := by
  have h : profile p =ᶠ[𝓝 r] fun x ↦ 2 * π * x :=
    (eventually_le_nhds hr).mono (fun _ hx ↦ (profile_spec p).small hx)
  rw [h.deriv_eq]
  simp

public theorem deriv_large {r : ℝ} (hr : 3/5 < r) : deriv (profile p) r = 0 := by
  have h : profile p =ᶠ[𝓝 r] fun _ ↦ meridianLength p :=
    (eventually_ge_nhds hr).mono (fun _ hx ↦ (profile_spec p).large hx)
  rw [h.deriv_eq]
  simp

private theorem deriv_twice_small {r : ℝ} (hr : r < 1/100) :
    deriv (deriv (profile p)) r = 0 := by
  have h : deriv (profile p) =ᶠ[𝓝 r] fun _ ↦ 2 * π := by
    filter_upwards [gt_mem_nhds hr] with x hx using deriv_small p hx
  rw [h.deriv_eq]
  simp

public theorem gauss_small {r : ℝ} (hr : r < 1/100) : gauss p r = 0 := by
  simp [gauss, deriv_twice_small p hr]

public theorem gauss_large {r : ℝ} (hr : 3/5 < r) : gauss p r = 0 := by
  have h : deriv (profile p) =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [lt_mem_nhds hr] with x hx using deriv_large p hx
  rw [gauss, h.deriv_eq]
  simp

public theorem gauss_nonneg (r : ℝ) : 0 ≤ gauss p r := by
  rcases le_or_gt r 0 with hr|hr
  · rw [gauss_small p (by linarith)]
  exact div_nonneg (neg_nonneg.mpr (profile_spec p).concave.deriv_nonpos)
    ((profile_spec p).pos hr).le

public theorem deriv2_profile (r : ℝ) :
    deriv (deriv (profile p)) r = -gauss p r * profile p r := by
  rcases le_or_gt r 0 with hr|hr
  · have h : r < 1/100 := by linarith
    rw [deriv_twice_small p h, gauss_small p h, neg_zero, zero_mul]
  rw [gauss, neg_div, neg_neg, div_mul_cancel₀ _ ((profile_spec p).pos hr).ne']

private theorem deriv_smooth : ContDiff ℝ ∞ (deriv (profile p)) :=
  (contDiff_infty_iff_deriv.mp (profile_spec p).smooth).2

public theorem gauss_pos : ∃ r ∈ Ioo (0:ℝ) (3/4), 0 < gauss p r := by
  obtain ⟨r,hr,h⟩ := exists_deriv_eq_slope _ (show (0:ℝ) < 3/4 by norm_num)
    (deriv_smooth p).continuous.continuousOn
    ((deriv_smooth p).differentiable (by simp)).differentiableOn
  rw [deriv_large p (by norm_num), deriv_small p (by norm_num)] at h
  refine ⟨r,hr,div_pos ?_ ((profile_spec p).pos hr.1)⟩
  rw [h, zero_sub, neg_div, neg_neg, sub_zero]
  positivity

public theorem continuous_gauss : Continuous (gauss p) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases le_or_gt r 0 with hr|hr
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [gt_mem_nhds (show r < 1/100 by linarith)] with x hx using
      (gauss_small p hx).symm
  have h := (contDiff_infty_iff_deriv.mp (deriv_smooth p)).2.continuous
  exact h.continuousAt.neg.div (profile_spec p).smooth.continuous.continuousAt
    ((profile_spec p).pos hr).ne'

end Yamabe.Surgery.Drilling.CigarProfile

end

end OAI
