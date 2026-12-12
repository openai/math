module
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollar
import Mathlib.Tactic.LinearCombination
public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Monopole.TorusCentralizers
import OAI.Yamabe.TorusCap.SpinGeometry.SpinAxialIdentities
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.TorusBasic

namespace OAI

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle.SpinBundle
open Yamabe.Monopole
open scoped Quaternion

theorem quat_rotate (z : Circle) (x : E4) :
    (Sp1.diag z : ℍ) * E4.quat x * (Sp1.diag z : ℍ) =
      E4.quat
        (E4.mk (((z : ℂ)^2).re * x 0 - ((z : ℂ)^2).im * x 1)
          (((z : ℂ)^2).im * x 0 + ((z : ℂ)^2).re * x 1)
          (x 2) (x 3)) := by
  have h : Complex.normSq (z : ℂ) = 1 := by simp
  rw [Complex.normSq_apply] at h
  simp only [Sp1.coe_diag, pow_two]
  apply Quaternion.ext <;> simp only [
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
    Quaternion.imK_coeComplex, E4.re_quat, E4.imI_quat, E4.imJ_quat, E4.imK_quat,
    Complex.mul_re, Complex.mul_im, E4.mk_apply, Matrix.cons_val]
  · ring
  · ring
  · linear_combination x 2 * h
  · linear_combination - x 3 * h

theorem diag_pi : Sp1.diag (Circle.exp Real.pi) = -1 := by
  apply Sp1.ext
  rw [Sp1.coe_diag, Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [Sp1.coe_neg, Sp1.coe_one]
  ext <;> simp

theorem coverHom_spin01 (s : ℝ) : Spin4.coverHom (spin01 s) = rot01SO s := by
  have h : SO4.mat (Spin4.coverHom (spin01 s)) = rot01 s := by
    refine ContinuousLinearMap.ext fun x => E4.quat.injective ?_
    rw [SO4.mat_apply, Spin4.quat_coverHom]
    simp only [spin01, Sp1.coe_inv, star_star]
    have hsq : ((Circle.exp (Real.pi * s) : ℂ)) ^ 2 =
        (AddCircle.toCircle (s : UnitAddCircle) : ℂ) := by
      rw [pow_two, ← Circle.coe_mul, ← Circle.exp_add, AddCircle.toCircle_apply_mk]
      ring_nf
    rw [quat_rotate, hsq, rot01_apply]
    rfl
  rw [rot01SO, ← h, Function.leftInverse_invFun SO4.mat_injective]

theorem coverHom_spin12 (p : Slope) : Spin4.coverHom (spin12 p) = rot p :=
  Spin4.coverHom_pick _

theorem coverHom_shift (p : Slope) (s : ℝ) :
    Spin4.coverHom (spin01 s * spin12 p) = shift p s := by
  rw [shift, map_mul, coverHom_spin01, coverHom_spin12]

theorem spin01_add_one (s : ℝ) : spin01 (s + 1) = -spin01 s := by
  simp [spin01, mul_add, Circle.exp_add, diag_pi]

theorem collar_real {p : Slope} {t : TorusAngles}
    (h : ∀ s : ℝ, axialTransport t (s + p.multiplicity) = axialTransport t s * GaugeGroup.z) (s : ℝ) :
    collar p t s = SpinGaugeGroup.proj0 (spin01 s * spin12 p, axialTransport t (p.multiplicity * s)) := by
  have period : Function.Periodic
      (fun r : ℝ => SpinGaugeGroup.proj0 (spin01 r * spin12 p, axialTransport t (p.multiplicity * r))) 1 := by
    intro r
    dsimp only
    rw [spin01_add_one, mul_add, mul_one, h]
    have hz : SpinGaugeGroup.proj0 (-1, GaugeGroup.z) = 1 := (SpinGaugeGroup.proj0_eq_one _).mpr (.inr rfl)
    rw [← mul_one (SpinGaugeGroup.proj0 (spin01 r * spin12 p, _)), ← hz, ← map_mul]
    congr 1
    exact Prod.ext (Prod.ext (by simp) (by simp)) rfl
  exact congrArg period.lift (Manifolds.coe_circleLog _)

end Yamabe.TorusCap.DiskBundle.SpinBundle

end
end
end OAI

/-! Periodic combined frame. -/

namespace OAI

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open SpinBundle
open Yamabe.Manifolds Yamabe.Monopole

private theorem smooth_spin (p : Slope) : Smooth ⊤ (fun x => spin01 x * spin12 p) := by
  have h : Smooth ⊤ (fun x => Sp1.diag (Circle.exp (Real.pi * x))) :=
    Sp1.smooth_diag.comp (CircleLie.smooth_exp.comp (smooth_const.mul smooth_id))
  exact (h.ginv.prodMk h).gmul smooth_const

private theorem smooth_shift (p : Slope) : Smooth ⊤ (shift p) := by
  rw [smooth_via_circle_iff]
  simp_rw [← coverHom_shift]
  exact Spin4.rot.smooth.comp (smooth_spin p)

private theorem real_formula {p : Slope} {t : TorusAngles}
    (h : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) (s : ℝ) :
    collar p t s = SpinGaugeGroup.proj (spin01 s * spin12 p, axialTransport t (p.multiplicity * s)) :=
  collar_real (fun _ => by rw [axialTransport_add, axialTransport_natCast, h]) s

theorem ok_P (p : Slope) : (framedTangentBundle p).Compatible (tube p) := by
  refine ⟨Bundle.regular_one, Bundle.smoothFrameOn_one.mpr ?_⟩
  exact ((smooth_shift p).comp (smooth_snd.apply 1)).smoothOn

theorem rot_collar (p : Slope) (t : TorusAngles) (y : UnitAddCircle) :
    SpinGaugeGroup.rot (collar p t y) = shift p y := by
  rw [collar]
  change SpinGaugeGroup.rot (SpinGaugeGroup.proj _) = _
  rw [SpinGaugeGroup.rot_proj]
  have e := coverHom_shift p (circleLog y)
  rw [coe_circleLog] at e
  exact e

theorem push_B_rot (p : Slope) (t : TorusAngles) :
    (framedSpinBundle p t).push SpinGaugeGroup.rot = framedTangentBundle p := by
  exact FramedBundle.ext (Bundle.push_one _) (funext fun _ => rot_collar p t _)

variable {p : Slope} {t : TorusAngles}

theorem adj_collar_real (h : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) (s : ℝ) :
    SpinGaugeGroup.adj (collar p t (s : UnitAddCircle)) =
      AdjointGaugeGroup.proj (axialTransport t (p.multiplicity * s)) := by
  rw [real_formula h, SpinGaugeGroup.adj_proj]

theorem smooth_collar (h : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) :
    Smooth ⊤ (collar p t) := by
  rw [smooth_via_circle_iff]
  simp_rw [real_formula h]
  exact SpinGaugeGroup.proj.smooth.comp ((smooth_spin p).prodMk ((smooth_axialTransport t).comp (smooth_const.mul smooth_id)))

theorem ok_B (h : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) :
    (framedSpinBundle p t).Compatible (tube p) := by
  refine ⟨Bundle.regular_one, Bundle.smoothFrameOn_one.mpr ?_⟩
  exact ((smooth_collar h).comp (smooth_snd.apply 1)).smoothOn

end Yamabe.TorusCap.DiskBundle

end
end
end OAI
