module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.Yamabe.Surgery.ToricCorner.FormsBasic
public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalProfile
public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalStretch
public import OAI.Yamabe.Surgery.ToricCorner.Labels

namespace OAI

/-!
The overlap of the toric metric with the seam chart. One has a static pin across the seam
and (after accounting for a transverse shear) a cusp metric in the other direction. The shear
itself is turned off outside a fixed multiple of the pin width. We take that multiple larger
than certain constants used for ramp estimates.
-/

@[expose] public section

noncomputable section

open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner

/-- Wave using which one turns off a shear outside a pinning collar. The
transition is supported in the normal interval from `2 * ExceptionalProfile.cut` to
`3 * ExceptionalProfile.cut`, measured in units of pin width. -/
def wave (z : ℝ) : ℝ :=
  z * Real.smoothTransition (8 - (z / ExceptionalProfile.cut)^2)

/-- Scaled wave in original momentum units. -/
def shearShift (s x : ℝ) : ℝ := s * wave (x / s)

/-- Static-width ray model for the overlap with a seam chart. -/
def Seam.plain (a : Seam) (s : ℝ) (p : Vec) : MetricCoefficients :=
  let q := p 1 + a.amt * shearShift s (p 0)
  let m := a.amt * deriv wave (p 0 / s)
  MetricCoefficients.pack !![ExceptionalProfile.U s (p 0) + m^2 / q^2, m/q^2; m/q^2, 1/q^2] (ExceptionalProfile.V s (p 0) + Real.log q)

theorem wave_contDiff : ContDiff ℝ ∞ wave := by
  unfold wave
  fun_prop

theorem wave_eventuallyEq {z : ℝ} (hz : |z| ≤ 2 * ExceptionalProfile.cut) :
    wave =ᶠ[𝓝 z] fun z => z := by
  have hc : 0 < ExceptionalProfile.cut := lt_of_lt_of_le zero_lt_one ExceptionalProfile.cut_one
  have hp : (z / ExceptionalProfile.cut)^2 < 7 := by
    have hab : |z / ExceptionalProfile.cut| ≤ 2 := by
      rwa [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    nlinarith [sq_abs (z / ExceptionalProfile.cut), abs_nonneg (z / ExceptionalProfile.cut)]
  have ht : Continuous (fun x => (x / ExceptionalProfile.cut)^2) := by fun_prop
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hp)] with x hx
  rw [wave, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem wave_eventuallyEq_zero {z : ℝ} (hz : 3 * ExceptionalProfile.cut ≤ |z|) :
    wave =ᶠ[𝓝 z] fun _ => 0 := by
  have hc : 0 < ExceptionalProfile.cut := lt_of_lt_of_le zero_lt_one ExceptionalProfile.cut_one
  have hp : 8 < (z / ExceptionalProfile.cut)^2 := by
    have hab : 3 ≤ |z / ExceptionalProfile.cut| := by
      rwa [abs_div, abs_of_pos hc, le_div_iff₀ hc]
    nlinarith [sq_abs (z / ExceptionalProfile.cut)]
  have ht : Continuous (fun x => (x / ExceptionalProfile.cut)^2) := by fun_prop
  filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hp)] with x hx
  rw [wave, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem wave_hasCompactSupport : HasCompactSupport wave := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (wave_eventuallyEq_zero h.le).eq_of_nhds)

end Yamabe.Surgery.ToricCorner

end

end

end OAI
