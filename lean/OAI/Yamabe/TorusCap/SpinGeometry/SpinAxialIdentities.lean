module
public import OAI.Yamabe.TorusCap.DiskBundleSpinAxialSymmetry
public import OAI.Yamabe.Monopole.GaugeGroupLie
public import OAI.Yamabe.Monopole.TorusLieCoord
public import OAI.Yamabe.Manifolds.Lie.Adjoint
public import OAI.Yamabe.Manifolds.Lie.Charts
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Monopole.TorusExp
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Lie.Model
import Mathlib.Tactic.Group

namespace OAI

/-! Axial parallel gauge. -/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Manifolds Yamabe.Monopole

theorem axialTransport_zero (t : TorusAngles) : axialTransport t 0 = 1 := by
  rw [axialTransport, zero_smul, TorusAngles.diag_zero, map_one, map_one]

theorem axialTransport_one (t : TorusAngles) : axialTransport t 1 = DiagonalTorus.gauge t.diag := by
  rw [axialTransport, one_smul]
  rfl

theorem axialTransport_add (t : TorusAngles) (r s : ℝ) : axialTransport t
    (r+s) = axialTransport t r * axialTransport t s := by
  simp only [axialTransport, add_smul, TorusAngles.diag_add, map_mul]

theorem axialTransport_natCast (t : TorusAngles) (n : ℕ) :
    axialTransport t n = DiagonalTorus.gauge t.diag ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, axialTransport_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, axialTransport_add, ih, axialTransport_one, pow_succ]

theorem axialSymmetry_one (t : TorusAngles) (a : UnitAddCircle) :
    axialSymmetry t 1 a = 1 := by
  simp [axialSymmetry]

theorem axialSymmetry_mul (t : TorusAngles) (k l : GaugeGroup) (a : UnitAddCircle) :
    axialSymmetry t (k*l) a = axialSymmetry t k a * axialSymmetry t l a := by
  unfold axialSymmetry
  group

theorem axialSymmetry_zero (t : TorusAngles) (k : GaugeGroup) : axialSymmetry t k 0 = k := by
  rw [axialSymmetry, circleLog_zero, axialTransport_zero]
  group

theorem axialSymmetry_real {t : TorusAngles} {k : GaugeGroup}
    (hk : Commute (DiagonalTorus.gauge t.diag) k)
    (r : ℝ) : axialSymmetry t k (r : UnitAddCircle) = axialTransport t r * k * (axialTransport t r)⁻¹ := by
  have period : Function.Periodic (fun x => axialTransport t x * k * (axialTransport t x)⁻¹) 1 := by
    intro x
    dsimp only
    rw [axialTransport_add, axialTransport_one, mul_assoc (axialTransport t x) _ k, hk.eq]
    group
  exact congrArg period.lift (coe_circleLog _)

private theorem axialTransport_eq_exp (t : TorusAngles) :
    axialTransport t = fun x => Lie.exp GaugeGroup (x • ((2 * Real.pi) • TorusAngles.lie t)) := by
  funext x
  change DiagonalTorus.gauge (x • t).diag = _
  rw [← TorusAngles.exp_lie, map_smul, smul_comm x]

theorem smooth_axialTransport (t : TorusAngles) : Smooth ⊤ (axialTransport t) := by
  rw [axialTransport_eq_exp]
  exact (Lie.smooth_exp GaugeGroup).comp (smooth_id.smul_const _)

theorem smoothOn_axialSymmetry (t : TorusAngles) :
    SmoothOn ⊤ (fun z : GaugeGroup × UnitAddCircle => axialSymmetry t z.1 z.2)
      {z | Commute (DiagonalTorus.gauge t.diag) z.1} := by
  intro z hz
  let r (a : UnitAddCircle) := coord z.2 a + circleLog z.2
  have hr : SmoothAt ⊤ r z.2 := SmoothAt.add (smoothWithin_coord_circle (by simp)) smoothAt_const
  have h : SmoothAt ⊤ (fun y : GaugeGroup × UnitAddCircle => axialTransport t (r y.2)) z :=
    (smooth_axialTransport t).comp_smoothAt (hr.comp smoothAt_snd)
  refine ((h.gmul smoothAt_fst).gmul h.ginv).smoothWithin.congr_of_mem ?_ hz
  intro y hy
  simpa [r, coord_circle] using axialSymmetry_real hy (r y.2)

theorem smooth_axialSymmetry {t : TorusAngles} {k : GaugeGroup}
    (hk : Commute (DiagonalTorus.gauge t.diag) k) : Smooth ⊤ (axialSymmetry t k) := by
  intro a
  exact (smoothOn_axialSymmetry t (k,a) hk).comp (smoothWithin_const.prodMk smoothWithin_id) (fun _ _ => hk)

theorem leftD_axialTransport (t : TorusAngles) (r v : ℝ) :
    Lie.logDerivative (axialTransport t) r v = v • ((2 * Real.pi) • TorusAngles.lie t) := by
  rw [axialTransport_eq_exp]
  exact Lie.logDerivative_exp_smul_apply ..

theorem leftD_axialTransport_inv (t : TorusAngles) (r v : ℝ) :
    Lie.logDerivative (fun x => (axialTransport t x)⁻¹) r v =
      (-v) • ((2 * Real.pi) • TorusAngles.lie t) := by
  rw [axialTransport_eq_exp]
  simp_rw [← Lie.exp_neg, ← smul_neg]
  rw [Lie.logDerivative_exp_smul_apply, smul_neg, neg_smul, smul_neg]

open scoped LieCharts in
theorem leftD_axialSymmetry_inv {t : TorusAngles} {k : GaugeGroup}
    (hk : Commute (DiagonalTorus.gauge t.diag) k) (a : UnitAddCircle) (v : ℝ) :
    Lie.logDerivative (fun x => (axialSymmetry t k x)⁻¹) a v =
      let w := v • ((2 * Real.pi) • TorusAngles.lie t)
      (-w) + Lie.Ad GaugeGroup (axialSymmetry t k a) w := by
  obtain ⟨r, rfl⟩ := show ∃ r : ℝ, (r : UnitAddCircle) = a from ⟨_, coe_circleLog a⟩
  let u (x : UnitAddCircle) := (axialSymmetry t k x)⁻¹
  have su : Smooth 1 u := ((smooth_axialSymmetry hk).of_le le_top).ginv
  have hdec : Lie.logDerivative (fun x : ℝ => u x) r v = Lie.logDerivative u r v := by
    show Manifolds.diff (u ∘ (fun x : ℝ => (x : UnitAddCircle))) r v = _
    rw [diff_comp su.smoothAt smooth_coe_circle.smoothAt, ContinuousLinearMap.comp_apply, diff_coe_circle]
    rfl
  let b (x : ℝ) := (axialTransport t x)⁻¹
  have sb : Smooth 1 b := ((smooth_axialTransport t).of_le le_top).ginv
  have he : (fun x => b x * u x) = fun x => k⁻¹ * b x := by
    funext x
    dsimp [u, b]
    rw [axialSymmetry_real hk]
    group
  have hd := congrArg (fun f => Lie.logDerivative f r v) he
  have hc : Lie.logDerivative (fun _ : ℝ => k⁻¹) r = 0 := diff_const ..
  rw [Lie.logDerivative_mul_apply sb.smoothAt (show SmoothAt 1 (fun x : ℝ => u x) r from (su.comp smooth_coe_circle).smoothAt), hdec,
      Lie.logDerivative_mul_apply smoothAt_const sb.smoothAt] at hd
  simp only [b, u, leftD_axialTransport_inv, inv_inv, hc, zero_apply, map_zero, zero_add,
    neg_smul, map_neg] at hd
  dsimp only
  rw [← hd, add_comm (-_), add_assoc, neg_add_cancel, add_zero]

end Yamabe.TorusCap

end
end
end OAI
