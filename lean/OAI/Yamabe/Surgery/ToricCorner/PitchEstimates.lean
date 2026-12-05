module

public import OAI.Yamabe.Surgery.ToricCorner.Pitch
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace OAI

public section
open scoped ContDiff
namespace Yamabe.Surgery.ToricCorner

theorem speed_const (c : ℝ) : speed (fun _ ↦ c) = fun _ ↦ 0 := by funext; simp [speed]

namespace ValidPitch

theorem const {c : ℝ} (hc : 0 < c) : ValidPitch (fun _ ↦ c) where
  pos _ := hc
  smooth := contDiff_const
  speed_nonneg _ := by simp [speed_const]
  speed_le _ := by norm_num [speed_const]
  acceleration _ := by simp [speed_const]

variable {w : ℝ → ℝ}

theorem speed_smooth (hw : ValidPitch w) : ContDiff ℝ ∞ (speed w) := by
  have hd : ContDiff ℝ ∞ (deriv w) := .deriv' (by simpa using hw.smooth)
  exact (contDiff_id.mul hd).div hw.smooth (fun y ↦ (hw.pos y).ne')

theorem accel_zero (hw : ValidPitch w) {y : ℝ} (hy : speed w y = 0) :
    deriv (speed w) y = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall (fun z ↦ hy.trans_le (hw.speed_nonneg z))

theorem monotoneOn (hw : ValidPitch w) : MonotoneOn w (Set.Ioi 0) := by
  have hd : Differentiable ℝ w := hw.smooth.differentiable (by simp)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) hd.continuous.continuousOn
    hd.differentiableOn ?_
  intro y hy
  have hy' : 0 < y := interior_subset hy
  have := (le_div_iff₀ (hw.pos y)).mp (hw.speed_nonneg y)
  rw [zero_mul] at this
  exact (mul_nonneg_iff_of_pos_left hy').mp this

theorem pow_div_monotoneOn (hw : ValidPitch w) :
    MonotoneOn (fun y ↦ y ^ 6 / w y) (Set.Ioi 0) := by
  have hd : Differentiable ℝ w := hw.smooth.differentiable (by simp)
  have hfd : Differentiable ℝ (fun y ↦ y ^ 6 / w y) :=
    (differentiable_pow 6).div hd (fun y ↦ (hw.pos y).ne')
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) hfd.continuous.continuousOn
    hfd.differentiableOn ?_
  intro y hy
  have hy' : 0 < y := interior_subset hy
  have := sub_nonneg.mpr ((div_le_iff₀ (hw.pos y)).mp (hw.speed_le y))
  refine le_of_le_of_eq ?_ ((hasDerivAt_pow 6 y).div (hd y).hasDerivAt (hw.pos y).ne').deriv.symm
  refine div_nonneg ?_ (sq_nonneg _)
  convert mul_nonneg (pow_nonneg hy'.le 5) this using 1
  ring

theorem le_of_le_twice (hw : ValidPitch w) {x y : ℝ} (hy : 0 < y) (hxy : x ≤ 2 * y)
    (hx : 0 < x) : w x ≤ 64 * w y := by
  refine (hw.monotoneOn hx (by show 0 < 2 * y; positivity) hxy).trans ?_
  have h := (div_le_div_iff₀ (hw.pos y) (hw.pos (2 * y))).mp
    (hw.pow_div_monotoneOn hy (by show 0 < 2 * y; positivity) (by linarith))
  exact (mul_le_mul_iff_right₀ (pow_pos hy 6)).mp (by convert h using 1; ring)

end ValidPitch

end Yamabe.Surgery.ToricCorner

end

end OAI
