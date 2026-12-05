module

public import OAI.Yamabe.TorusCap.TraceDecomposition
public import OAI.Yamabe.TorusCap.BoundaryGaugeParallel
public import OAI.Yamabe.TorusCap.LowModes.Representations
import OAI.Yamabe.TorusCap.CollarGauge.GaugeParallelIdentities
import OAI.Yamabe.TorusCap.BoundaryGauge.Equivariance
import OAI.Yamabe.Gauge.ActionRestriction
import OAI.Yamabe.Gauge.ActionOperations

namespace OAI

/-!
# Equivariance of the tangential splitting

Each sector in the splitting at `t` carries a linear action of the
connected centralizer. This file constructs it for the hard sectors
(`TangentialTrace.posRep`, `TangentialTrace.negRep`, `TangentialTrace.longitudinalRep`), and gives equivariance for
the hard and soft sectors (`TangentialTrace.p_equiv`, etc.).
-/

set_option autoImplicit false

public section
noncomputable section

open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap

variable (t : TorusAngles)

theorem parallelInclusion_act_sub (g : CentralizerGroup t.roots) (u : TangentialTrace) :
    traceGaugeAction.act (parallelInclusion t g) u - referenceTrace t = traceGaugeAction.lin (parallelInclusion t g) (u - referenceTrace t) := by
  rw [map_sub]
  exact (congrArg (traceGaugeAction.act (parallelInclusion t g) u - ·) (parallelInclusion_act_reference t g).symm).trans
    (add_sub_add_right_eq_sub ..)

theorem torusInclusion_act_sub (g : CentralizerGroup ∅) (u : TangentialTrace) :
    traceGaugeAction.act (torusInclusion g) u - referenceTrace t = traceGaugeAction.lin (torusInclusion g) (u - referenceTrace t) := by
  rw [← parallelInclusion_incl t g, parallelInclusion_act_sub]

namespace TangentialTrace

theorem projection_parallelInclusion (s : SpectralComponent) (g : CentralizerGroup t.roots)
    (u : TangentialTrace) :
    projection t s (traceGaugeAction.lin (parallelInclusion t g) u) = traceGaugeAction.lin (parallelInclusion t g) (projection t s u) :=
  proj_lin _ (parallelInclusion_act_reference t g) s u

def partRep (s : SpectralComponent) : SmoothRepresentation (CentralizerGroup t.roots) (part t s) :=
  (traceGaugeAction.toSmoothRepresentation.pull (parallelInclusion t)).retract (component t s) (part t s).subtypeL
    (show Function.LeftInverse (component t s) (part t s).subtypeL from component_coe_self t s) (by
      intro g v
      change (component t s (traceGaugeAction.lin (parallelInclusion t g) v) : TangentialTrace) = _
      rw [coe_component, projection_parallelInclusion, projection_coe_self]
      rfl)

theorem coe_partRep_lin (s : SpectralComponent) (g : CentralizerGroup t.roots) (v : part t s) :
    ((partRep t s).lin g v : TangentialTrace) = traceGaugeAction.lin (parallelInclusion t g) v := by
  rw [partRep, SmoothRepresentation.retract_lin_apply]
  change (component t s (traceGaugeAction.lin (parallelInclusion t g) v) : TangentialTrace) = _
  rw [coe_component, projection_parallelInclusion, projection_coe_self]

theorem component_equiv (s : SpectralComponent) (g : CentralizerGroup t.roots) (u : TangentialTrace) :
    component t s (traceGaugeAction.lin (parallelInclusion t g) u) = (partRep t s).lin g (component t s u) := by
  apply Subtype.ext
  rw [coe_component, coe_partRep_lin, coe_component, projection_parallelInclusion]

abbrev posRep : SmoothRepresentation (CentralizerGroup t.roots) (pos t) := partRep t .positive

theorem p_equiv (g : CentralizerGroup t.roots) (u : TangentialTrace) :
    positiveProjection t (traceGaugeAction.lin (parallelInclusion t g) u) = (posRep t).lin g (positiveProjection t u) :=
  component_equiv ..

abbrev negRep : SmoothRepresentation (CentralizerGroup t.roots) (neg t) := partRep t .negative

theorem n_equiv (g : CentralizerGroup t.roots) (u : TangentialTrace) :
    negativeProjection t (traceGaugeAction.lin (parallelInclusion t g) u) = (negRep t).lin g (negativeProjection t u) :=
  component_equiv ..

abbrev longitudinalRep : SmoothRepresentation (CentralizerGroup t.roots) (longitudinal t) :=
    partRep t .longitudinal

theorem l_equiv (g : CentralizerGroup t.roots) (u : TangentialTrace) :
    longitudinalProjection t (traceGaugeAction.lin (parallelInclusion t g) u) = (longitudinalRep t).lin g (longitudinalProjection t u) :=
  component_equiv ..

private theorem eval_zero_parallelInclusion (g : CentralizerGroup t.roots) (u : TangentialTrace) :
    traceGaugeAction.lin (parallelInclusion t g) u 0 = TangentialFiber.uniformAct g.val (u 0) := by
  rw [lin_apply, parallelInclusion_eval, parallelGauge_zero]

theorem axialProjection_equiv (g : CentralizerGroup t.roots) (u : TangentialTrace) :
    axialProjection t (traceGaugeAction.lin (parallelInclusion t g) u) = (LowModes.axialRepresentation t).lin g (axialProjection t u) := by
  apply Subtype.ext
  rw [coe_axialProjection, LowModes.axialRepresentation_coe, coe_axialProjection, projection_parallelInclusion, eval_zero_parallelInclusion, TangentialFiber.a_uniformAct]

theorem transverseProjection_equiv (g : CentralizerGroup t.roots) (u : TangentialTrace) :
    transverseProjection t (traceGaugeAction.lin (parallelInclusion t g) u) = (LowModes.transverseRepresentation t).lin g (transverseProjection t u) := by
  apply Subtype.ext
  rw [coe_transverseProjection, LowModes.transverseRepresentation_coe, coe_transverseProjection, projection_parallelInclusion, eval_zero_parallelInclusion, TangentialFiber.a_uniformAct, TangentialFiber.a_uniformAct, ComplexAdjoint.gauge_mk]

theorem spinorProjection_equiv (g : CentralizerGroup t.roots) (u : TangentialTrace) :
    spinorProjection t (traceGaugeAction.lin (parallelInclusion t g) u) = (LowModes.spinorRepresentation t).lin g (spinorProjection t u) := by
  apply Subtype.ext
  rw [coe_spinorProjection, LowModes.spinorRepresentation_coe, coe_spinorProjection, projection_parallelInclusion, eval_zero_parallelInclusion, TangentialFiber.v_uniformAct]

theorem mk_equiv (g : CentralizerGroup t.roots) (p₀ : pos t) (n₀ : neg t) (l₀ : longitudinal t)
    (x₀ : LowModes.axialSpace t) (z₀ : LowModes.transverseSpace t) (w₀ : LowModes.spinorSpace t) :
    mk t ((posRep t).lin g p₀) ((negRep t).lin g n₀) ((longitudinalRep t).lin g l₀)
        ((LowModes.axialRepresentation t).lin g x₀) ((LowModes.transverseRepresentation t).lin g z₀) ((LowModes.spinorRepresentation t).lin g w₀) =
      traceGaugeAction.lin (parallelInclusion t g) (mk t p₀ n₀ l₀ x₀ z₀ w₀) := by
  apply ext_split t
  · rw [p_mk, p_equiv, p_mk]
  · rw [n_mk, n_equiv, n_mk]
  · rw [l_mk, l_equiv, l_mk]
  · rw [axialProjection_mk, axialProjection_equiv, axialProjection_mk]
  · rw [transverseProjection_mk, transverseProjection_equiv, transverseProjection_mk]
  · rw [spinorProjection_mk, spinorProjection_equiv, spinorProjection_mk]

end TangentialTrace
end Yamabe.TorusCap

end

end

end OAI
