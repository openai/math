module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Smooth monotone stretching of the cusp radius and estimates for its derivative.
-/

namespace OAI

public section
noncomputable section

open Filter Topology
open scoped ContDiff

namespace Yamabe.LowerBound.CuspStretch

/-- Nonincreasing cutoff of the cuff tail. -/
def radialCutoff (δ p : ℝ) : ℝ :=
  Real.smoothTransition ((3 * δ - p) / δ)

/-- Replace the signed radial coordinate by a positive radius. -/
def radius (δ p : ℝ) : ℝ :=
  radialCutoff δ p * (δ * Real.exp (p - 3 * δ)) + (1 - radialCutoff δ p) * p

/-- Radius with the stretch. -/
@[expose] def stretchedRadius (δ : ℝ) (N : ℕ) (p : ℝ) : ℝ :=
  radius δ p * Real.exp (-(N * radialCutoff δ p))

/-- Log derivative at stretch parameter zero. -/
def logarithmicSpeed (δ p : ℝ) : ℝ := deriv (radius δ) p / radius δ p

/-- Relative speed gain. -/
def relativeGain (δ p : ℝ) : ℝ := -deriv (radialCutoff δ) p / logarithmicSpeed δ p

variable {δ p : ℝ}

lemma radialCutoff_contDiff : ContDiff ℝ ∞ (radialCutoff δ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma radialCutoff_nonneg : 0 ≤ radialCutoff δ p := Real.smoothTransition.nonneg _

private lemma radialCutoff_le : radialCutoff δ p ≤ 1 := Real.smoothTransition.le_one _

lemma radius_contDiff : ContDiff ℝ ∞ (radius δ) := by
  have hb := radialCutoff_contDiff (δ := δ)
  unfold radius
  fun_prop

lemma stretchedRadius_contDiff {N : ℕ} : ContDiff ℝ ∞ (stretchedRadius δ N) := by
  have hb := radialCutoff_contDiff (δ := δ)
  have hr := radius_contDiff (δ := δ)
  unfold stretchedRadius
  fun_prop

variable (hδ : 0 < δ)
include hδ

lemma radialCutoff_one (hp : p ≤ 2 * δ) : radialCutoff δ p = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))

lemma radialCutoff_zero (hp : 3 * δ ≤ p) : radialCutoff δ p = 0 :=
  Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ hδ).mpr (by linarith))

private lemma radialCutoff_anti : Antitone (radialCutoff δ) :=
  fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left h _) hδ.le)

lemma radius_pos : 0 < radius δ p := by
  unfold radius
  rcases (radialCutoff_le (δ := δ) (p := p)).eq_or_lt with h | h
  · rw [h, sub_self, zero_mul, add_zero]
    positivity
  · have hp : 2 * δ < p := lt_of_not_ge fun h' => h.ne (radialCutoff_one hδ h')
    exact add_pos_of_nonneg_of_pos (mul_nonneg radialCutoff_nonneg (by positivity))
      (mul_pos (sub_pos.mpr h) (by linarith))

private lemma deriv_term_nonneg :
    0 ≤ deriv (radialCutoff δ) p * (δ * Real.exp (p - 3 * δ) - p) := by
  rcases lt_or_ge p (2 * δ) with hp | hp
  · have h : radialCutoff δ =ᶠ[𝓝 p] fun _ => 1 :=
      (eventually_lt_nhds hp).mono fun _ h => radialCutoff_one hδ h.le
    rw [h.deriv_eq, deriv_const, zero_mul]
  rcases lt_or_ge (3 * δ) p with hp' | hp'
  · have h : radialCutoff δ =ᶠ[𝓝 p] fun _ => 0 :=
      (lt_mem_nhds hp').mono fun _ h => radialCutoff_zero hδ h.le
    rw [h.deriv_eq, deriv_const, zero_mul]
  refine mul_nonneg_of_nonpos_of_nonpos (radialCutoff_anti hδ).deriv_nonpos (sub_nonpos.mpr ?_)
  exact (mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.mpr
    (sub_nonpos.mpr hp'))).trans (by linarith)

private lemma deriv_radius_pos : 0 < deriv (radius δ) p := by
  have hb := (contDiff_infty_iff_deriv.mp (radialCutoff_contDiff (δ := δ))).1 p
  unfold radius
  have hi := hasDerivAt_id' p
  have he' := (hi.sub_const (3 * δ)).exp.const_mul δ
  rw [((hb.hasDerivAt.fun_mul he').fun_add ((hb.hasDerivAt.const_sub 1).fun_mul hi)).deriv]
  have he : 0 < δ * Real.exp (p - 3 * δ) := by positivity
  have hterm := deriv_term_nonneg (p := p) hδ
  rcases (radialCutoff_le (δ := δ) (p := p)).eq_or_lt with h | h
  · rw [h]
    linarith
  · linarith [mul_nonneg (radialCutoff_nonneg (δ := δ) (p := p)) he.le]

lemma logarithmicSpeed_pos : 0 < logarithmicSpeed δ p :=
  div_pos (deriv_radius_pos hδ) (radius_pos hδ)

lemma logarithmicSpeed_contDiff : ContDiff ℝ ∞ (logarithmicSpeed δ) :=
  (contDiff_infty_iff_deriv.mp radius_contDiff).2.div radius_contDiff
    (fun _ => (radius_pos hδ).ne')

lemma relativeGain_nonneg : 0 ≤ relativeGain δ p :=
  div_nonneg (neg_nonneg.mpr (radialCutoff_anti hδ).deriv_nonpos) (logarithmicSpeed_pos hδ).le

lemma relativeGain_contDiff : ContDiff ℝ ∞ (relativeGain δ) :=
  (contDiff_infty_iff_deriv.mp radialCutoff_contDiff).2.neg.div (logarithmicSpeed_contDiff hδ)
    (fun _ => (logarithmicSpeed_pos hδ).ne')

variable (N : ℕ)

lemma stretchedRadius_pos : 0 < stretchedRadius δ N p :=
  mul_pos (radius_pos hδ) (Real.exp_pos _)

lemma stretchedRadius_bulk (hp : 3 * δ ≤ p) : stretchedRadius δ N p = p := by
  simp [stretchedRadius, radius, radialCutoff_zero hδ hp]

lemma deriv_stretchedRadius :
    deriv (stretchedRadius δ N) p = stretchedRadius δ N p * logarithmicSpeed δ p * (1 + N * relativeGain δ p) := by
  have hr := (contDiff_infty_iff_deriv.mp (radius_contDiff (δ := δ))).1 p
  have hb := (contDiff_infty_iff_deriv.mp (radialCutoff_contDiff (δ := δ))).1 p
  have hr0 := (radius_pos (p := p) hδ).ne'
  have hr'0 := (deriv_radius_pos (p := p) hδ).ne'
  unfold stretchedRadius relativeGain logarithmicSpeed
  rw [(hr.hasDerivAt.fun_mul (hb.hasDerivAt.const_mul (N : ℝ)).fun_neg.exp).deriv]
  field_simp

lemma deriv_stretchedRadius_pos : 0 < deriv (stretchedRadius δ N) p := by
  rw [deriv_stretchedRadius hδ]
  have hg := relativeGain_nonneg (p := p) hδ
  exact mul_pos (mul_pos (stretchedRadius_pos hδ N) (logarithmicSpeed_pos hδ)) (by positivity)

lemma stretchedRadius_strictMono : StrictMono (stretchedRadius δ N) :=
  strictMono_of_deriv_pos fun _ => deriv_stretchedRadius_pos hδ N

end Yamabe.LowerBound.CuspStretch

end

end

end OAI
