module

public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.TorusCap.BoundaryGaugeProblem
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import OAI.Yamabe.TorusCap.Boundary.GaugeTube
import OAI.Yamabe.TorusCap.Boundary.GaugeOnAction
import OAI.Yamabe.TorusCap.Boundary.CollarTrace
import OAI.Yamabe.TorusCap.Boundary.CollarGaugeTrace
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Gauge.FramedTrace
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.Gauge.TransportProperness

namespace OAI

open Yamabe.TorusCap.Boundary.Collar

/-! Concrete interior problem on a cuff satisfies the abstract axioms. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
noncomputable section
namespace Yamabe.TorusCap
open Manifolds Monopole Gauge Sobolev
open scoped Yamabe.NormedInstances

sobModels X E
variable [HasBoundaryCharts X ⊤] [CompactSpace X]

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}
  [Fact (B.bundle.Regular ⊤)] {q : Equation X}
  (h : Boundary.Collar.CollarCompatible t B q)
include h

theorem collarProblem_good : (collarProblem t B q).IsEquivariantProblem :=
  { action := configurationAction_good B.bundle (gaugeOrder+1)
    representation := outputRepresentation_good B.bundle gaugeOrder
    surjective := by
      change Function.Surjective (gaugeTrace t B (gaugeOrder+2)).dLie
      rw [dLie_gaugeTrace h.tube h.bundle]
      borelize X
      exact lieTrace_surjective h.tube h.bundle
    contDiff_tr := TangentialTrace.coeTrace.symm.contDiff.comp (configurationTrace t B (gaugeOrder+1)).contDiff
    contDiff_f := contDiff_Q B.bundle gaugeOrder h.validEquation
    f_action := Q_act B.bundle gaugeOrder h.validEquation
    tr_action := by
      borelize X
      intro (g : SobolevGaugeGroup B.bundle (gaugeOrder+2)) (x : ConfigurationSpace B.bundle (gaugeOrder+1))
      let tr (x : ConfigurationSpace B.bundle (gaugeOrder+1)) := TangentialTrace.coeTrace.symm (configurationTrace t B (gaugeOrder+1) x)
      let gt := gaugeTrace t B (gaugeOrder+2) g
      have tr_eval (x) : (tr x : Tor3 → TangentialFiber) = configurationPointwiseTrace t B (configuration x) := funext fun y => by
        dsimp only [tr]; rw [TangentialTrace.coeTrace_symm_apply, h.configurationTrace_eval]
      have gt_eval : (gt : Tor3 → GaugeGroup) = fun y => SpinGaugeGroup.vert (cutH t B B g.val (0, y)) :=
        funext (gaugeTrace_apply h.tube h.bundle g)
      have hg : B.bundle.SmoothBundleMap B.bundle 1 g.val := by
        simpa only [Nat.cast_one] using g.hSm (k := 1)
          (by have := high_order (gaugeOrder+2); omega)
      change tr ((configurationAction B.bundle (gaugeOrder+1)).act g x) = traceGaugeAction.act gt (tr x)
      refine TangentialTrace.ext fun y => ?_
      rw [traceGaugeAction_act_eq_onGauge, gt_eval, tr_eval, tr_eval, config_configurationAction_act,
        configurationPointwiseTrace_act h.tube h.bundle h.bundle rfl hg g.rot] }

omit [HasBoundaryCharts X ⊤] in
theorem collarProblem_traceGauge_eq_one_iff (g : SobolevGaugeGroup B.bundle (gaugeOrder+2)) :
    (collarProblem t B q).gaugeTrace g = 1 ↔ ∀ y, g (t.centralSlice y) = 1 := by
  let gt := gaugeTrace t B (gaugeOrder+2) g
  have eq (y) : gt y = 1 ↔ g (t.centralSlice y) = 1 := by
    have a : SpinGaugeGroup.gauge (gt y) =
        (B.frame (0, y))⁻¹ * g (t.centralSlice y) * B.frame (0, y) :=
      comb_gaugeTrace h.tube h.bundle g y
    rw [← SpinGaugeGroup.gauge_injective.eq_iff, map_one, a, mul_assoc,
      inv_mul_eq_one, eq_comm, mul_eq_right]
  change gt = 1 ↔ _
  exact ⟨fun h' y => (eq y).mp (by rw [h']; rfl),
    fun h' => GaugeTrace.ext fun y => (eq y).mpr (h' y)⟩

theorem collarProblem_dirFree [ConnectedSpace X]
    {g : (collarProblem t B q).GaugeGroup} {x : (collarProblem t B q).Configurations}
    (hg : (collarProblem t B q).action.act g x = x)
    (ht : (collarProblem t B q).gaugeTrace g = 1) :
    g = 1 :=
  configurationAction_unique (m := gaugeOrder+1) (B := B.bundle) (t.centralSlice 0) hg
    ((collarProblem_traceGauge_eq_one_iff h g).mp ht 0)

end Yamabe.TorusCap

end
end
end OAI
