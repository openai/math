module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OAI

/-! # Smooth hinge for depth clamping -/

public noncomputable section
open scoped ContDiff
open Set
namespace Yamabe.Surgery.ToricCorner.PitchProfile

/-- Rounding width for corners of a piecewise-linear depth graph. -/
@[expose] def roundWidth : ℝ := 0.0000001

lemma roundWidth_pos : 0 < roundWidth := by norm_num [roundWidth]

def smoothCutoff (z : ℝ) : ℝ := Real.smoothTransition (z / roundWidth)

lemma smoothCutoff_smooth : ContDiff ℝ ∞ smoothCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_id.div_const roundWidth)

lemma smoothCutoff_lower (z) : 0 ≤ smoothCutoff z := Real.smoothTransition.nonneg _

lemma smoothCutoff_upper (z) : smoothCutoff z ≤ 1 := Real.smoothTransition.le_one _

lemma smoothCutoff_zero {z} (hz : z ≤ 0) : smoothCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hz roundWidth_pos.le)

lemma smoothCutoff_one {z} (hz : roundWidth ≤ z) : smoothCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div roundWidth_pos).mpr hz)

lemma smoothCutoff_mono : Monotone smoothCutoff := fun _ _ h ↦
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right h roundWidth_pos.le)

lemma smoothCutoff_deriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ z, |deriv smoothCutoff z| ≤ C := by
  have h : Continuous (fun z ↦ |deriv smoothCutoff z|) :=
    (smoothCutoff_smooth.continuous_deriv (by simp)).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := roundWidth)).bddAbove_image h.continuousOn
  have hp : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 C, hp, fun z ↦ ?_⟩
  rcases lt_or_ge z 0 with hz | hz
  · have he : smoothCutoff =ᶠ[nhds z] fun _ => 0 :=
      (gt_mem_nhds hz).mono (fun _ hx ↦ smoothCutoff_zero (le_of_lt hx))
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact hp.le
  rcases lt_or_ge roundWidth z with hz' | hz'
  · have he : smoothCutoff =ᶠ[nhds z] fun _ => 1 :=
      (lt_mem_nhds hz').mono (fun _ hx ↦ smoothCutoff_one (le_of_lt hx))
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact hp.le
  exact (hC ⟨z, ⟨hz, hz'⟩, rfl⟩).trans (le_max_right _ _)

open intervalIntegral

/-- Smooth nonnegative-part function; exactly zero to the left, exactly
slope one after a short turn. -/
def hinge (z : ℝ) : ℝ := ∫ t in 0..z, smoothCutoff t

private lemma int_smoothCutoff (a b) : IntervalIntegrable smoothCutoff MeasureTheory.volume a b :=
  smoothCutoff_smooth.continuous.intervalIntegrable _ _

lemma hasDerivAt_hinge (z) : HasDerivAt hinge (smoothCutoff z) z :=
  integral_hasDerivAt_right (int_smoothCutoff _ _)
    smoothCutoff_smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    smoothCutoff_smooth.continuous.continuousAt

lemma hinge_smooth : ContDiff ℝ ∞ hinge := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun z ↦ (hasDerivAt_hinge z).differentiableAt, ?_⟩
  have : deriv hinge = smoothCutoff := funext (fun z ↦ (hasDerivAt_hinge z).deriv)
  rw [this]
  exact smoothCutoff_smooth

private lemma hinge_sub (x y) : hinge y - hinge x = ∫ t in x..y, smoothCutoff t :=
  integral_interval_sub_left (int_smoothCutoff _ _) (int_smoothCutoff _ _)

lemma hinge_mono : Monotone hinge := by
  intro x y hxy
  rw [← sub_nonneg, hinge_sub]
  exact integral_nonneg hxy (fun t _ ↦ smoothCutoff_lower t)

lemma hinge_sub_upper {x y} (hxy : x ≤ y) : hinge y - hinge x ≤ y - x := by
  rw [hinge_sub]
  calc
    _ ≤ ∫ _t in x..y, (1 : ℝ) :=
      integral_mono hxy (int_smoothCutoff _ _) intervalIntegrable_const smoothCutoff_upper
    _ = _ := by simp

lemma hinge_sub_tail {x y} (hx : roundWidth ≤ x) (hxy : x ≤ y) :
    hinge y - hinge x = y - x := by
  rw [hinge_sub]
  calc
    _ = ∫ _t in x..y, (1 : ℝ) := by
      refine integral_congr ?_
      rw [uIcc_of_le hxy]
      exact fun t ht ↦ smoothCutoff_one (hx.trans ht.1)
    _ = _ := by simp

lemma hinge_zero {z} (hz : z ≤ 0) : hinge z = 0 := by
  unfold hinge
  calc
    _ = ∫ _t in (0 : ℝ)..z, (0 : ℝ) := by
      refine integral_congr ?_
      rw [uIcc_of_ge hz]
      exact fun t ht ↦ smoothCutoff_zero ht.2
    _ = _ := by simp

lemma hinge_nonneg (z) : 0 ≤ hinge z := by
  rcases le_total z 0 with hz | hz
  · exact (hinge_zero hz).ge
  · exact (hinge_zero le_rfl).symm.trans_le (hinge_mono hz)

lemma hinge_lower (z) : z - roundWidth ≤ hinge z := by
  rcases le_total z roundWidth with hz | hz
  · exact (sub_nonpos.mpr hz).trans (hinge_nonneg z)
  · rw [← hinge_sub_tail le_rfl hz]
    exact sub_le_self _ (hinge_nonneg _)

lemma hinge_upper {z} (hz : 0 ≤ z) : hinge z ≤ z := by
  simpa only [hinge_zero le_rfl, sub_zero] using hinge_sub_upper hz

end Yamabe.Surgery.ToricCorner.PitchProfile

end

end OAI
