module

public import OAI.Yamabe.Surgery.ToricCorner.ShearScale

namespace OAI

/-! The cuspidal end of a ray. -/

public section
noncomputable section
open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner
namespace Shear

/-- Product of two cusps, in positive quadrant. -/
@[expose] def cusp (p : Vec) : MetricCoefficients :=
  MetricCoefficients.pack !![((p 0)^2)⁻¹, 0; 0, ((p 1)^2)⁻¹] (Real.log (p 0) + Real.log (p 1))

/-- Bounds for a product of cusps, also a special case of the pin bounds. -/
@[expose] def CuspLaw (C : ℝ) : Prop :=
  ∀ (p : Vec), 0 < p 0 → 0 < p 1 → Bounds cusp p C (p 0) (p 1) ∧ SmallDefects cusp p 0

theorem cut_pos : 0 < ExceptionalProfile.cut := zero_lt_one.trans_le ExceptionalProfile.cut_one

theorem ax_continuous (a : Seam) : Continuous a.ax := by unfold Seam.ax; fun_prop

variable {s : ℝ} {p : Vec}

/-- At zero shear and outside the unit pin core, we are exactly cuspidal. -/
theorem recipe_zero (hs : 0 < s) (hx : s ≤ |p 0|) (c : ℝ) :
    recipe 0 s c 1 p = cusp p := by
  simp [recipe, disp, slope, accel, ExceptionalProfile.U_tail hs hx, ExceptionalProfile.V_tail hs hx, cusp]

private theorem farWave {x : ℝ} (hs : 0 < s) (hx : 3 * ExceptionalProfile.cut * s < x) :
    wave =ᶠ[𝓝 (x / s)] fun _ => 0 :=
  wave_eventuallyEq_zero (((le_div_iff₀ hs).mpr hx.le).trans (le_abs_self _))

theorem far_disp (hs : 0 < s) (hx : 3 * ExceptionalProfile.cut * s < p 0) (A : ℝ) :
    disp A s p = p 1 := by
  simp [disp, shearShift, (farWave hs hx).eq_of_nhds]

theorem cut_lt_far {x : ℝ} (hs : 0 < s) (hx : 3 * ExceptionalProfile.cut * s < x) :
    ExceptionalProfile.cut * s < x :=
  (mul_le_mul_of_nonneg_right (by linarith [cut_pos] : ExceptionalProfile.cut ≤ 3 * ExceptionalProfile.cut) hs.le).trans_lt hx

theorem lt_far {x : ℝ} (hs : 0 < s) (hx : 3 * ExceptionalProfile.cut * s < x) : s < x :=
  (le_mul_of_one_le_left hs.le ExceptionalProfile.cut_one).trans_lt (cut_lt_far hs hx)

theorem far_tail (a : Seam) (hs : 0 < s) (hx : 3 * ExceptionalProfile.cut * s < p 0) (c : ℝ) :
    tail a s c 1 p = cusp p := by
  have h' := (farWave hs hx).deriv_eq
  have h'' := (farWave hs hx).deriv.deriv_eq
  simp only [deriv_const'] at h' h''
  rw [tail_eq_recipe, ← recipe_zero hs ((lt_far hs hx).le.trans (le_abs_self _)) c]
  simp [recipe, far_disp hs hx, slope, accel, h', h'']

variable {a : Seam} {w : ℝ → ℝ} {r : ℝ}

theorem far (hw : ValidPitch w) (hx : 3 * ExceptionalProfile.cut * w (a.ax p) < p 0) :
    rayField a w r p = cusp p := by
  have hs := hw.pos (a.ax p)
  rw [rayField, ExceptionalProfile.stretchFactor_tail hs _ ((cut_lt_far hs hx).le.trans (le_abs_self _))]
  exact far_tail a hs hx _

theorem far_germ (hw : ValidPitch w) (hx : 3 * ExceptionalProfile.cut * w (a.ax p) < p 0) :
    rayField a w r =ᶠ[𝓝 p] cusp := by
  have hc : Continuous (fun z => 3 * ExceptionalProfile.cut * w (a.ax z)) :=
    continuous_const.mul (hw.smooth.continuous.comp (ax_continuous a))
  filter_upwards [hc.continuousAt.eventually_lt (continuous_apply 0).continuousAt hx] with z hz
  exact far hw hz

end Shear
end Yamabe.Surgery.ToricCorner

end

end

end OAI
