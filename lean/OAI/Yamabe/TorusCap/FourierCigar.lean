module
public import OAI.Yamabe.TorusCap.FourierCigarData
import OAI.Yamabe.TorusCap.LowModeAnalysis.Parallel
import Mathlib.Tactic.LinearCombination

namespace OAI

/-! Full and physical incoming spaces and cigar boundary lemmas. -/

noncomputable section
namespace Yamabe.TorusCap
open Yamabe Monopole Sobolev OAI.Yamabe.Boundary Manifolds
open Yamabe.Gauge (gaugeOrder)
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 8

namespace FullTrace.FourierCoordinates

/-! ## Hard incoming isomorphisms -/

private theorem compress (t v) :
    let a := tan (plus t (ofTan v))
    let b := tan (minus t (ofTan v))
    a - b = TangentialTrace.projection t .positive v - TangentialTrace.projection t .negative v ∧
    a + b = TangentialTrace.projection t .positive v + TangentialTrace.projection t .negative v + TangentialTrace.projection t .longitudinal v := by
  constructor
  · have h := congrArg tan (plus_reflect_sub t (ofTan v))
    rwa [reflect_ofTan, tan_ofTan, map_sub, tan_reflect, tan_ofTan] at h
  · have h := congrArg tan (plus_minus_lowMode t (ofTan v))
    rw [map_add, map_add, tan_lowMode, tan_ofTan] at h
    exact add_right_cancel (h.trans (TangentialTrace.projection_split t v).symm)

public theorem plus_liftPlus (t v) :
    plus t (liftPlus t v) = liftPlus t v := by
  simp only [liftPlus, ContinuousLinearMap.comp_apply, plus_plus]

private theorem liftPlus_eq (t v) :
    liftPlus t v = plus t (ofTan v) + plus t (ofTan v) - ofTan (TangentialTrace.projection t .positive v) := by
  have h := plus_reflect_plus t (ofTan v)
  rw [tan_ofTan] at h
  simp [liftPlus, ← h]

public theorem tan_liftPlus (t v) :
    tan (liftPlus t v) = TangentialTrace.projection t .positive v + TangentialTrace.projection t .longitudinal v := by
  rw [liftPlus_eq, map_sub, map_add, tan_ofTan]
  obtain ⟨d, s⟩ := compress t v
  linear_combination (norm := abel) s + d

public theorem liftPlus_tan_plus (t u) :
    liftPlus t (tan (plus t u)) = plus t u := by
  rw [liftPlus_eq, ← plus_reflect_plus, plus_plus,
    reflect_eq, map_sub, map_add, plus_plus]
  abel

public theorem minus_liftMinus (t v) :
    minus t (liftMinus t v) = liftMinus t v := by
  simp only [liftMinus, ContinuousLinearMap.comp_apply, minus_minus]

private theorem liftMinus_eq (t v) :
    liftMinus t v = minus t (ofTan v) + minus t (ofTan v) - ofTan (TangentialTrace.projection t .negative v) := by
  have h := minus_reflect_minus t (ofTan v)
  rw [tan_ofTan] at h
  simp [liftMinus, ← h]

public theorem tan_liftMinus (t v) :
    tan (liftMinus t v) = TangentialTrace.projection t .negative v + TangentialTrace.projection t .longitudinal v := by
  rw [liftMinus_eq, map_sub, map_add, tan_ofTan]
  obtain ⟨d, s⟩ := compress t v
  linear_combination (norm := abel) s - d

public theorem liftMinus_tan_minus (t u) :
    liftMinus t (tan (minus t u)) = minus t u := by
  rw [liftMinus_eq, ← minus_reflect_minus, minus_minus,
    reflect_eq, map_sub, map_add, minus_minus]
  abel

/-! ## Low-mode transverse projection -/

public theorem lowModeZ_lowModeZ (t u) : lowModeZ t (lowModeZ t u) = lowModeZ t u := by
  simp [lowModeZ, tan_ofTan]

public theorem lowMode_lowModeZ (t u) : lowMode t (lowModeZ t u) = lowModeZ t u := by
  simp [lowModeZ, lowMode_ofTan, TangentialTrace.ofZ_apply]

public theorem lowModeZ_lowMode (t u) : lowModeZ t (lowMode t u) = lowModeZ t u := by
  simp [lowModeZ, tan_lowMode]

private theorem axial (t w) :
    (TangentialTrace.projection t .low w 0).connection 0 = (TangentialTrace.axialProjection t w : GaugeAlgebra) := by
  rw [TangentialTrace.axialProjection_apply, TangentialTrace.lowModeCoord_axialProjection]

private theorem transverse1 (t w) :
    (TangentialTrace.projection t .low w 0).connection 1 = ComplexAdjoint.re (TangentialTrace.transverseProjection t w) := by
  rw [TangentialTrace.transverseProjection_apply, TangentialTrace.lowModeCoord_transverseProjection, ComplexAdjoint.re_mk]

private theorem transverse2 (t w) :
    (TangentialTrace.projection t .low w 0).connection 2 = ComplexAdjoint.im (TangentialTrace.transverseProjection t w) := by
  rw [TangentialTrace.transverseProjection_apply, TangentialTrace.lowModeCoord_transverseProjection, ComplexAdjoint.im_mk]

private theorem spin (t w) :
    (TangentialTrace.projection t .low w 0).spinor = (TangentialTrace.spinorProjection t w : Spinor) := by
  rw [TangentialTrace.spinorProjection_apply, TangentialTrace.lowModeCoord_spinorProjection]

private theorem lowModeZ_eval (t u y) :
    (lowModeZ t u).eval y =
      BoundaryFiber.ofTan (TangentialTrace.projection t .low (TangentialTrace.ofZ t (TangentialTrace.transverseProjection t (tan u))) y) := by
  simp [lowModeZ, eval_ofTan, TangentialTrace.ofZ_apply]

private theorem inner_eval_lowModeZ (t u v y) :
    ⟪(lowModeZ t u).eval y, (lowMode t v).eval y⟫ =
      ⟪(lowMode t u).eval y, (lowModeZ t v).eval y⟫ := by
  rw [lowModeZ_eval, lowModeZ_eval, BoundaryFiber.inner_ofTan_left, BoundaryFiber.inner_ofTan_right,
    ← eval_tan, ← eval_tan, tan_lowMode, tan_lowMode]
  obtain ⟨g, hg⟩ := TangentialTrace.parallel_transport_exists t y
  have transport (w) := hg _ (TangentialTrace.parallel_projection_lowMode t w)
  simp only [transport, TangentialFiber.inner_eq, Fin.sum_univ_three, TangentialFiber.a_uniformAct,
    TangentialFiber.v_uniformAct, axial, transverse1, transverse2, spin]
  simp

public theorem l2inner_lowModeZ (t) (u v : FullTrace) :
    (∫ y, ⟪(lowModeZ t u).eval y, v.eval y⟫) = ∫ y, ⟪u.eval y, (lowModeZ t v).eval y⟫ := by
  rw [← lowMode_lowModeZ t u, l2inner_lowMode, ← lowMode_lowModeZ t v, ← l2inner_lowMode t u]
  simp_rw [inner_eval_lowModeZ]

/-! ## Cigar -/

private theorem energy_flip (t) (u : FullTrace) :
    (∫ y, ⟪u.eval y, BoundaryFiber.boundaryHessian t u.eval y⟫) =
      ∫ y, ⟪BoundaryFiber.boundaryHessian t u.eval y, u.eval y⟫ := by
  exact congrArg _ (funext fun _ => real_inner_comm _ _)

public theorem primal_flux {t} {u : FullTrace}
    (hp : TangentialTrace.positiveProjection t (tan u) = 0)
    (hl : TangentialTrace.longitudinalProjection t (tan u) = 0) :
    (∫ y, ⟪u.eval y, BoundaryFiber.boundaryHessian t u.eval y⟫) ≤ 0 := by
  rw [energy_flip]
  exact energy_nonpos (by rw [← TangentialTrace.ofP_p, hp, map_zero]) (by rw [← TangentialTrace.ofL_l, hl, map_zero])

public theorem dual_flux {t} {u : FullTrace} (hu : plus t u + lowModeZ t u = u) :
    0 ≤ ∫ y, ⟪u.eval y, BoundaryFiber.boundaryHessian t u.eval y⟫ := by
  rw [energy_flip]
  apply energy_nonneg
  rw [← hu, map_add, minus_plus, ← lowMode_lowModeZ, minus_lowMode, zero_add]

public theorem primal_axial {t : TorusAngles} {u : FullTrace} (ht : t.res = ∅)
    (hz : TangentialTrace.transverseProjection t (tan u) = 0)
    (hB : ∀ y, BoundaryFiber.boundaryHessian t u.eval y = 0) :
    (u.eval 0).tan.connection 1 = 0 ∧ (u.eval 0).tan.connection 2 = 0 ∧ (u.eval 0).tan.spinor = 0 := by
  have hw : TangentialTrace.spinorProjection t (tan u) = 0 := (LowModes.subsingleton_spinorSpace ht).allEq _ _
  rw [← eval_tan, ← (lowMode_eq_self_iff t u).mpr hB, tan_lowMode,
    transverse1, transverse2, spin, hz, hw]
  simp

public theorem dual_transverse {t} {u : FullTrace} (hu : plus t u + lowModeZ t u = u)
    (hB : ∀ y, BoundaryFiber.boundaryHessian t u.eval y = 0) :
    (u.eval 0).normal = 0 ∧ (u.eval 0).tan.connection 0 = 0 ∧ (u.eval 0).tan.spinor = 0 := by
  have he : lowModeZ t u = u := by
    have hp : plus t u = 0 := by rw [← (lowMode_eq_self_iff t u).mpr hB, plus_lowMode]
    rwa [hp, zero_add] at hu
  rw [← he, lowModeZ_eval, BoundaryFiber.tan_ofTan, axial, spin]
  simp

end FullTrace.FourierCoordinates
end Yamabe.TorusCap

end
end OAI

namespace OAI

/-! Full/tangential incoming isomorphisms, soft Z symmetry, and cigar
boundary positivity and rigidity using the two trace splittings. -/

public section
namespace Yamabe.TorusCap
open Yamabe Monopole Sobolev OAI.Yamabe.Boundary Manifolds
open Yamabe.Gauge (gaugeOrder)
open scoped RealInnerProductSpace

namespace FullTrace

/-! ## Hard incoming isomorphisms -/

theorem plus_liftPlus (t) (v) :
    plus t (liftPlus t v) = liftPlus t v :=
  FourierCoordinates.plus_liftPlus t v

theorem tan_liftPlus (t) (v) :
    tan (liftPlus t v) = TangentialTrace.projection t .positive v + TangentialTrace.projection t .longitudinal v :=
  FourierCoordinates.tan_liftPlus t v

theorem liftPlus_tan_plus (t) (u) :
    liftPlus t (tan (plus t u)) = plus t u :=
  FourierCoordinates.liftPlus_tan_plus t u

theorem minus_liftMinus (t) (v) :
    minus t (liftMinus t v) = liftMinus t v :=
  FourierCoordinates.minus_liftMinus t v

theorem tan_liftMinus (t) (v) :
    tan (liftMinus t v) = TangentialTrace.projection t .negative v + TangentialTrace.projection t .longitudinal v :=
  FourierCoordinates.tan_liftMinus t v

theorem liftMinus_tan_minus (t) (u) :
    liftMinus t (tan (minus t u)) = minus t u :=
  FourierCoordinates.liftMinus_tan_minus t u

/-! ## Soft Z projection -/

theorem lowModeZ_lowModeZ (t) (u) : lowModeZ t (lowModeZ t u) = lowModeZ t u :=
  FourierCoordinates.lowModeZ_lowModeZ t u

theorem lowMode_lowModeZ (t) (u) : lowMode t (lowModeZ t u) = lowModeZ t u :=
  FourierCoordinates.lowMode_lowModeZ t u

theorem lowModeZ_lowMode (t) (u) : lowModeZ t (lowMode t u) = lowModeZ t u :=
  FourierCoordinates.lowModeZ_lowMode t u

theorem l2inner_lowModeZ (t) (u v : FullTrace) :
    (∫ y, ⟪(lowModeZ t u).eval y, v.eval y⟫) = ∫ y, ⟪u.eval y, (lowModeZ t v).eval y⟫ :=
  FourierCoordinates.l2inner_lowModeZ t u v

/-! ## Cigar boundary flux -/

theorem primal_flux {t} {u : FullTrace} (hp : TangentialTrace.positiveProjection t (tan u) = 0)
    (hl : TangentialTrace.longitudinalProjection t (tan u) = 0) :
    (∫ y, ⟪u.eval y, BoundaryFiber.boundaryHessian t u.eval y⟫) ≤ 0 :=
  FourierCoordinates.primal_flux hp hl

theorem dual_flux {t} {u : FullTrace} (hu : plus t u + lowModeZ t u = u) :
    0 ≤ ∫ y, ⟪u.eval y, BoundaryFiber.boundaryHessian t u.eval y⟫ :=
  FourierCoordinates.dual_flux hu

theorem primal_axial {t : TorusAngles} {u : FullTrace} (ht : t.res = ∅)
    (hz : TangentialTrace.transverseProjection t (tan u) = 0)
    (hB : ∀ y, BoundaryFiber.boundaryHessian t u.eval y = 0) :
    (u.eval 0).tan.connection 1 = 0 ∧ (u.eval 0).tan.connection 2 = 0 ∧ (u.eval 0).tan.spinor = 0 :=
  FourierCoordinates.primal_axial ht hz hB

theorem dual_transverse {t} {u : FullTrace} (hu : plus t u + lowModeZ t u = u)
    (hB : ∀ y, BoundaryFiber.boundaryHessian t u.eval y = 0) :
    (u.eval 0).normal = 0 ∧ (u.eval 0).tan.connection 0 = 0 ∧ (u.eval 0).tan.spinor = 0 :=
  FourierCoordinates.dual_transverse hu hB

end FullTrace

end Yamabe.TorusCap

end

end OAI
