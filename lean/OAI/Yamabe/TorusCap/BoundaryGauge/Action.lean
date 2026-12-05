module
public import OAI.Yamabe.TorusCap.BoundaryFieldAction
public import OAI.Yamabe.TorusCap.BoundaryFieldTrace
public import OAI.Yamabe.TorusCap.BoundaryFieldSliceData
public import OAI.Yamabe.Gauge.AffineAction
public import OAI.Yamabe.Gauge.BoundaryGroup
public import OAI.Yamabe.Manifolds.Lie.Charts
import OAI.Yamabe.TorusCap.BoundaryGauge.Lift
import OAI.Yamabe.TorusCap.BoundaryGauge.GaugeTraces
import OAI.Yamabe.TorusCap.BoundaryFieldSliceCalculus
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Gauge.ActionDifferential

namespace OAI

/-!
# Constructing the boundary gauge action

Lift the linear representation and shift via trace operations. Identify
pointwise with `onGauge` to deduce the action axioms. Differentiate along
one-parameter subgroups.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge.Action

open Yamabe Manifolds Monopole Gauge Boundary.Collar

local notation "BoundaryGauges" => GaugeTrace (gaugeOrder + 2)

private theorem lin_exists :
    ∃ ρ : SmoothRepresentation BoundaryGauges TangentialTrace, ρ.CompactDerivative ∧
      ∀ (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3), ρ.lin g u y = TangentialFiber.uniformAct (g y) (u y) := by
  obtain ⟨T, hT, he⟩ := GaugeTrace.exists_postcomp (gaugeOrder+2)
    (fun z => (TangentialFiber.uniformAct z).toContinuousLinearMap)
    (smooth_cle_iff.mp TangentialFiber.uniformAct.smooth)
  exact lift_rep (fun (g : BoundaryGauges) y => TangentialFiber.uniformAct (g y))
    (by simp; intros; rfl) (by simp; intros; rfl) T hT (fun g y v => by rw [he]; rfl)

private theorem shift_exists :
    ∃ S : BoundaryGauges → TangentialTrace, Smooth ⊤ S ∧
      ∀ (g : BoundaryGauges) (y : Tor3), S g y = onGauge g 0 y := by
  obtain ⟨P, hP⟩ := act_split
  have h : Smooth ⊤ (fun g : BoundaryGauges => g.matrix) := GaugeTrace.smooth_mat
  refine ⟨fun g => TraceOps.shift P g.matrix (g⁻¹).matrix,
    (h.clm _).clm_apply (h.comp smooth_id.ginv), fun g y => ?_⟩
  rw [TraceOps.shift_apply, eval_mat_inv, eval_mat, Function.comp_apply]
  apply TangentialFiber.ext
  · intro i
    rw [TangentialFiber.a_mk, ← act_shift (smooth_gauge g), hP, onGauge_a]
    simp
  · simp [onGauge_v]

private theorem action_exists :
    ∃ a : AffineAction BoundaryGauges TangentialTrace, a.toSmoothRepresentation.CompactDerivative ∧
      (∀ (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3), a.lin g u y = TangentialFiber.uniformAct (g y) (u y)) ∧
      (∀ (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3), a.act g u y = onGauge g u y) := by
  obtain ⟨ρ, hgood, hl⟩ := lin_exists
  obtain ⟨S, hS, hs⟩ := shift_exists
  have ha (g : BoundaryGauges) (u : TangentialTrace) (y) : (ρ.lin g u + S g : TangentialTrace) y = onGauge g u y := by
    rw [TangentialTrace.add_apply, hl, hs]
    have h := onGauge_sub g u 0 y
    rw [Pi.zero_apply, sub_zero] at h
    rw [← h, sub_add_cancel]
  have hm (g h : BoundaryGauges) : S (g*h) = ρ.lin g (S h) + S g := by
    apply TangentialTrace.ext
    intro y
    rw [ha, hs, show ⇑(S h) = onGauge h 0 from funext (hs h)]
    exact congrFun (onGauge_mul (smooth_gauge g) (smooth_gauge h) 0) y
  exact ⟨⟨ρ, S, hS, hm⟩, hgood, hl, ha⟩

public def traceGaugeAction : AffineAction BoundaryGauges TangentialTrace := action_exists.choose

public theorem traceGaugeAction_good : traceGaugeAction.toSmoothRepresentation.CompactDerivative :=
  action_exists.choose_spec.1

public theorem lin_apply (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3) :
    traceGaugeAction.lin g u y = TangentialFiber.uniformAct (g y) (u y) :=
  action_exists.choose_spec.2.1 g u y

private theorem action_eq (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3) :
    traceGaugeAction.act g u y = onGauge g u y :=
  action_exists.choose_spec.2.2 g u y

public theorem act_a (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3) (i : Fin 3) :
    (traceGaugeAction.act g u y).connection i =
      Lie.Ad GaugeGroup (g y) ((u y).connection i) + Lie.logDerivative (fun z => (g z)⁻¹) y (Hexagonal.e i) := by
  rw [action_eq, onGauge_a]

public theorem act_v (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3) :
    (traceGaugeAction.act g u y).spinor = Spinor.gauge (g y) (u y).spinor := by
  rw [action_eq, onGauge_v]

private theorem deriv_action (u : TangentialTrace) (ξ : GaugeOrderTrace GaugeAlgebra) :
    HasDerivAt (fun s => traceGaugeAction.act (path ξ s) u) (traceGaugeAction.velocity u ξ) 0 :=
  traceGaugeAction.hasDerivAt_exp_smul u ξ

public theorem velocity_v (u : TangentialTrace)
    (ξ : Boundary.Trace (gaugeOrder + 2) GaugeAlgebra) (y : Tor3) :
    (traceGaugeAction.velocity u ξ y).spinor =
      Spinor.act (ξ.eval y) (u y).spinor :=
  TraceOps.velocity_spin (deriv_action u ξ) y (path_rep_deriv ξ y)
    (u y).spinor (fun _ => act_v _ _ _)

public theorem velocity_a (u : TangentialTrace)
    (ξ : Boundary.Trace (gaugeOrder + 2) GaugeAlgebra) (y : Tor3) (i : Fin 3) :
    (traceGaugeAction.velocity u ξ y).connection i =
      -(sliceDerivative i ξ.eval y + Lie.ad GaugeGroup ((u y).connection i) (ξ.eval y)) := by
  apply act_injective
  rw [map_neg, map_add, act_ad, ← sliceDerivative_clm (smooth_hi ξ)]
  refine TraceOps.velocity_mat Spinor.act (u := u) (U := fun s => (path ξ s).matrix)
    ?_ (deriv_action u ξ) ?_ ?_ y i ?_ ?_
  · rw [path_zero, traceGaugeAction.one_act]
  · have h : Smooth ⊤ (fun s => (path ξ s).matrix) :=
      GaugeTrace.smooth_mat.comp (smooth_path ξ)
    exact (smooth_iff.mp h).differentiable (by simp) 0
  · intro z
    simp only [eval_mat, Function.comp_apply]
    exact path_rep_deriv ξ z
  · rw [eval_mat, path_zero]
    exact rep_one
  · intro s
    rw [eval_mat, action_eq, Function.comp_apply]
    exact mat_connection (smooth_gauge _) u y i

end Yamabe.TorusCap.BoundaryGauge.Action

end
end OAI

namespace OAI

/-! Boundary gauge action. -/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Filter Topology

/-- Full boundary gauge group in trace regularity. -/
abbrev BoundaryGauges := GaugeTrace (gaugeOrder + 2)

/-- Full gauge action on tangential traces. -/
def traceGaugeAction : AffineAction BoundaryGauges TangentialTrace :=
    BoundaryGauge.Action.traceGaugeAction

theorem lin_apply (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3) :
    traceGaugeAction.lin g u y = TangentialFiber.uniformAct (g y) (u y) :=
  BoundaryGauge.Action.lin_apply g u y

theorem act_a (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3) (i : Fin 3) :
    (traceGaugeAction.act g u y).connection i =
      Lie.Ad GaugeGroup (g y) ((u y).connection i) + Lie.logDerivative (fun z => (g z)⁻¹) y (Hexagonal.e i) :=
  BoundaryGauge.Action.act_a g u y i

theorem act_v (g : BoundaryGauges) (u : TangentialTrace) (y : Tor3) :
    (traceGaugeAction.act g u y).spinor = Spinor.gauge (g y) (u y).spinor :=
  BoundaryGauge.Action.act_v g u y

theorem velocity_a (u : TangentialTrace) (ξ : Boundary.Trace (gaugeOrder + 2) GaugeAlgebra)
    (y : Tor3) (i : Fin 3) :
    (traceGaugeAction.velocity u ξ y).connection i =
      -(sliceDerivative i ξ.eval y + Lie.ad GaugeGroup ((u y).connection i) (ξ.eval y)) :=
  BoundaryGauge.Action.velocity_a u ξ y i

theorem velocity_v (u : TangentialTrace) (ξ : Boundary.Trace (gaugeOrder + 2) GaugeAlgebra)
    (y : Tor3) :
    (traceGaugeAction.velocity u ξ y).spinor =
      Spinor.act (ξ.eval y) (u y).spinor :=
  BoundaryGauge.Action.velocity_v u ξ y

theorem traceGaugeAction_good : traceGaugeAction.toSmoothRepresentation.CompactDerivative :=
  BoundaryGauge.Action.traceGaugeAction_good

end Yamabe.TorusCap

end

end OAI
