module
public import OAI.Yamabe.TorusCap.BoundaryGauge.Action
public import OAI.Yamabe.TorusCap.FullTrace.Identities
import OAI.Yamabe.TorusCap.TangentialDerivative
import OAI.Yamabe.TorusCap.TangentialFiber.Isometry
import OAI.Yamabe.TorusCap.Boundary.GaugeOnAction
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeCovariantDerivative
import OAI.Yamabe.Monopole.GaugeGroupAd
import OAI.Yamabe.Gauge.VelocityEquivariance

namespace OAI

/-! Gauge intertwining of the longitudinal, soft and spectral pieces. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge.Equivariance

open Yamabe Manifolds Monopole Gauge Boundary.Collar

theorem velocity_referenceTrace (t : TorusAngles) (ξ : Lie BoundaryGauges) :
    traceGaugeAction.velocity (referenceTrace t) ξ = -(TangentialTrace.grad t ξ) := by
  change Boundary.Trace (gaugeOrder + 2) GaugeAlgebra at ξ
  apply TangentialTrace.ext
  intro y
  rw [TangentialTrace.neg_apply]
  apply TangentialFiber.ext
  · intro i
    simp [velocity_a, TangentialTrace.grad_a, ← GaugeGroup.lie_ad]
  · simp [velocity_v, TangentialTrace.grad_v]

private theorem lin_grad {t t' : TorusAngles} (g : BoundaryGauges)
    (hg : traceGaugeAction.act g (referenceTrace t) = referenceTrace t') (ξ : Lie BoundaryGauges) :
    traceGaugeAction.lin g (TangentialTrace.grad t ξ) = TangentialTrace.grad t' (Lie.Ad BoundaryGauges g ξ) := by
  have h := traceGaugeAction.velocity_act g (referenceTrace t) ξ
  rw [hg, velocity_referenceTrace, velocity_referenceTrace, map_neg, neg_inj] at h
  exact h.symm

private theorem nabla_lin {t t' : TorusAngles} (g : BoundaryGauges)
    (hg : traceGaugeAction.act g (referenceTrace t) = referenceTrace t') (u : TangentialTrace) (i) (y) :
    nablaTangentialFiber t' i (traceGaugeAction.lin g u) y =
      TangentialFiber.uniformAct (g y) (nablaTangentialFiber t i u y) := by
  have hr : onGauge g (referenceTrace t) = fun _ => flatReference t' := by
    funext z
    rw [← traceGaugeAction_act_eq_onGauge, hg, referenceTrace_apply]
  rw [show ⇑(referenceTrace t) = fun _ => flatReference t by exact funext (referenceTrace_apply t)] at hr
  rw [show ⇑(traceGaugeAction.lin g u) = _ from funext (lin_apply g u)]
  exact Boundary.TemporalGauge.nablaTangentialFiber_onGauge g.smooth_one hr i u.smooth y

private theorem B_lin {t t' : TorusAngles} (g : BoundaryGauges)
    (hg : traceGaugeAction.act g (referenceTrace t) = referenceTrace t') (u : TangentialTrace) (y) :
    boundaryHessian t' (traceGaugeAction.lin g u) y = TangentialFiber.uniformAct (g y) (boundaryHessian t u y) := by
  simp only [boundaryHessian, nabla_lin g hg, TangentialFiber.sym_uniformAct, map_sum]

theorem proj_lin {t t' : TorusAngles} (g : BoundaryGauges)
    (hg : traceGaugeAction.act g (referenceTrace t) = referenceTrace t')
    (s : TangentialTrace.SpectralComponent) (u : TangentialTrace) :
    TangentialTrace.projection t' s (traceGaugeAction.lin g u) = traceGaugeAction.lin g (TangentialTrace.projection t s u) := by
  refine TangentialTrace.projection_intertwine (t₁ := t) (t₂ := t') (traceGaugeAction.lin g).toContinuousLinearMap
    ?_ ?_ (fun ξ => ⟨_, lin_grad g hg ξ⟩) s u
  · intro w μ hw y
    change boundaryHessian t' (traceGaugeAction.lin g w) y = μ • traceGaugeAction.lin g w y
    rw [B_lin g hg, hw, lin_apply, map_smul]
  · intro w hw i y
    change nablaTangentialFiber t' i (traceGaugeAction.lin g w) y = 0
    rw [nabla_lin g hg, hw, map_zero]

end Yamabe.TorusCap.BoundaryGauge.Equivariance

end
end
end OAI

namespace OAI

/-! Gauge equivariance of spectral projections. -/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Filter Topology

theorem velocity_referenceTrace (t : TorusAngles) (ξ : Lie BoundaryGauges) :
    traceGaugeAction.velocity (referenceTrace t) ξ = -(TangentialTrace.grad t ξ) :=
  BoundaryGauge.Equivariance.velocity_referenceTrace t ξ

theorem proj_lin {t t' : TorusAngles} (g : BoundaryGauges)
    (hg : traceGaugeAction.act g (referenceTrace t) = referenceTrace t')
    (s : TangentialTrace.SpectralComponent) (u : TangentialTrace) :
    TangentialTrace.projection t' s (traceGaugeAction.lin g u) = traceGaugeAction.lin g (TangentialTrace.projection t s u) :=
  BoundaryGauge.Equivariance.proj_lin g hg s u

end Yamabe.TorusCap

end

end OAI
