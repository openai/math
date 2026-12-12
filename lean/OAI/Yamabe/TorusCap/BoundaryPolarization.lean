module

public import OAI.Yamabe.TorusCap.TracePolarization
public import OAI.Yamabe.TorusCap.LowModePolarization
public import OAI.Yamabe.TorusCap.TraceDecomposition
public import OAI.Yamabe.TorusCap.BoundaryGaugeParallel
import OAI.Yamabe.Monopole.TorusLie
import OAI.Yamabe.Monopole.TorusMatterAct
import OAI.Yamabe.TorusCap.TangentialDerivative
import OAI.Yamabe.TorusCap.BoundaryFieldLaws
import OAI.Yamabe.Sobolev.TorusDerivatives
import OAI.Yamabe.TorusCap.BoundaryGauge.Equivariance
import OAI.Yamabe.TorusCap.CollarGauge.GaugeParallelIdentities

/-!
The standard polarization commutes with projection to the boundary modes and respects the
weak and incoming boundary conditions.
-/

namespace OAI

public noncomputable section
namespace Yamabe.TorusCap
open Monopole Manifolds Sobolev Gauge

/-! ## Commutation with the gradient and Hessian -/

private theorem center_diag (t : TorusAngles) (i : Fin 3) : ∃ s, TorusAngles.lie s =
    (flatReference t).connection i := by
  rw [a_center, Pi.single_apply]
  split
  · exact ⟨_, map_smul _ _ _⟩
  · exact ⟨0, map_zero _⟩

theorem bracket_center_referenceStructure (t : TorusAngles) (i : Fin 3) (x : GaugeAlgebra) :
    GaugeAlgebra.bracket ((flatReference t).connection i) (GaugeAlgebra.referenceStructure x) = GaugeAlgebra.referenceStructure (GaugeAlgebra.bracket ((flatReference t).connection i) x) := by
  obtain ⟨s, hs⟩ := center_diag t i
  rw [← hs]
  apply GaugeAlgebra.root_ext
  intro a
  rw [GaugeAlgebra.root_bracket_lift, GaugeAlgebra.root_referenceStructure, GaugeAlgebra.root_referenceStructure, GaugeAlgebra.root_bracket_lift, Axis.eval_polarizationAxis,
    mul_left_comm]

theorem act_center_referenceStructure (t : TorusAngles) (i : Fin 3) (v : Spinor) :
    Spinor.act ((flatReference t).connection i) (Spinor.referenceStructure v) = Spinor.referenceStructure (Spinor.act ((flatReference t).connection i) v) := by
  obtain ⟨s, hs⟩ := center_diag t i
  rw [← hs]
  apply Spinor.ext
  intro w
  rw [Spinor.act_lie, Spinor.referenceStructure_apply, Spinor.referenceStructure_apply, Spinor.act_lie, mul_left_comm]

private theorem sym_diag (i : Fin 3) (w : TangentialFiber) :
    TangentialFiber.sym i (TangentialFiber.diag GaugeAlgebra.referenceStructure Spinor.referenceStructure w) = TangentialFiber.diag GaugeAlgebra.referenceStructure Spinor.referenceStructure (TangentialFiber.sym i w) := by
  symm
  apply TangentialFiber.diag_sym
  intro v
  rw [Spinor.cliff_apply, Spinor.cliff_apply]
  exact DFunLike.congr_fun (Spinor.referenceStructure_comm _).eq v

theorem TangentialTrace.grad_gaugeTraceStructure (t : TorusAngles)
    (ξ : Boundary.Trace (gaugeOrder + 2) GaugeAlgebra) :
    grad t (gaugeTraceStructure ξ) = traceStructure (grad t ξ) := by
  have hξ : Smooth 1 ξ.eval := ξ.smooth_eval (k := 1) (by norm_num [gaugeOrder, baseOrder_eq])
  apply TangentialTrace.ext
  intro y
  rw [traceStructure_apply]
  apply TangentialFiber.ext
  · intro i
    rw [grad_a, funext (eval_gaugeTraceStructure ξ), sliceDerivative_clm hξ, bracket_center_referenceStructure, TangentialFiber.a_diag, grad_a, map_add]
  · rw [grad_v, TangentialFiber.v_diag, grad_v, map_zero]

theorem vel_gaugeTraceStructure (t : TorusAngles) (ξ : Lie BoundaryGauges) :
    traceGaugeAction.velocity (referenceTrace t) (gaugeTraceStructure ξ) = traceStructure (traceGaugeAction.velocity (referenceTrace t) ξ) := by
  rw [velocity_referenceTrace, velocity_referenceTrace, TangentialTrace.grad_gaugeTraceStructure, map_neg]

theorem nablaTang_traceStructure (t : TorusAngles) (i : Fin 3) (u : TangentialTrace) (y : Tor3) :
    nablaTangentialFiber t i (traceStructure u) y = TangentialFiber.diag GaugeAlgebra.referenceStructure Spinor.referenceStructure (nablaTangentialFiber t i u y) := by
  rw [nablaTangentialFiber, nablaTangentialFiber, funext (traceStructure_apply u), sliceDerivative_clm u.smooth, map_add, add_right_inj]
  apply TangentialFiber.ext
  · intro j
    rw [TangentialFiber.a_adjoint, TangentialFiber.a_diag, bracket_center_referenceStructure, TangentialFiber.a_diag, TangentialFiber.a_adjoint]
  · rw [TangentialFiber.v_adjoint, TangentialFiber.v_diag, act_center_referenceStructure, TangentialFiber.v_diag, TangentialFiber.v_adjoint]

theorem boundaryB_traceStructure (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    boundaryHessian t (traceStructure u) y = TangentialFiber.diag GaugeAlgebra.referenceStructure Spinor.referenceStructure (boundaryHessian t u y) := by
  simp only [boundaryHessian, nablaTang_traceStructure, sym_diag, map_sum]

/-! ## Hard splitting -/

theorem TangentialTrace.proj_traceStructure (t : TorusAngles) (s : SpectralComponent)
    (u : TangentialTrace) :
    projection t s (traceStructure u) = traceStructure (projection t s u) := by
  refine projection_intertwine traceStructure.toCLM ?_ ?_ (fun ξ => ⟨_, (grad_gaugeTraceStructure t ξ).symm⟩) s u
  · intro w μ hw y
    rw [boundaryB_traceStructure, hw, traceStructure_apply, map_smul]
  · intro w hw i y
    rw [nablaTang_traceStructure, hw, map_zero]

def modeStructure (t : TorusAngles) (s : TangentialTrace.SpectralComponent) : ComplexStructure
    (TangentialTrace.part t s) :=
  traceStructure.restrict _ fun x hx =>
    (TangentialTrace.mem_part ..).mpr (by rw [TangentialTrace.proj_traceStructure, (TangentialTrace.mem_part ..).mp hx])

theorem coe_modeStructure (t : TorusAngles) (s : TangentialTrace.SpectralComponent)
    (x : TangentialTrace.part t s) :
    (modeStructure t s x : TangentialTrace) = traceStructure x :=
  ComplexStructure.coe_restrict ..

theorem TangentialTrace.component_traceStructure (t : TorusAngles) (s : SpectralComponent)
    (u : TangentialTrace) :
    component t s (traceStructure u) = modeStructure t s (component t s u) := by
  apply Subtype.ext
  rw [coe_modeStructure, coe_component, coe_component, proj_traceStructure]

abbrev positiveStructure (t : TorusAngles) : ComplexStructure (TangentialTrace.pos t) :=
    modeStructure t .positive

@[simp] theorem TangentialTrace.p_traceStructure (t : TorusAngles) (u : TangentialTrace) : positiveProjection t (traceStructure u) = positiveStructure t (positiveProjection t u) :=
  component_traceStructure ..

abbrev negativeStructure (t : TorusAngles) : ComplexStructure (TangentialTrace.neg t) :=
    modeStructure t .negative

@[simp] theorem TangentialTrace.n_traceStructure (t : TorusAngles) (u : TangentialTrace) : negativeProjection t (traceStructure u) = negativeStructure t (negativeProjection t u) :=
  component_traceStructure ..

abbrev longitudinalStructure (t : TorusAngles) : ComplexStructure
    (TangentialTrace.longitudinal t) := modeStructure t .longitudinal

@[simp] theorem TangentialTrace.l_traceStructure (t : TorusAngles) (u : TangentialTrace) : longitudinalProjection t (traceStructure u) = longitudinalStructure t (longitudinalProjection t u) :=
  component_traceStructure ..

/-! ## Soft coordinates -/

@[simp] theorem TangentialTrace.x_traceStructure (t : TorusAngles) (u : TangentialTrace) : axialProjection t (traceStructure u) = axialStructure t (axialProjection t u) := by
  apply Subtype.ext
  rw [coe_axialProjection, coe_axialStructure, coe_axialProjection, proj_traceStructure, traceStructure_apply, TangentialFiber.a_diag]

@[simp] theorem TangentialTrace.z_traceStructure (t : TorusAngles) (u : TangentialTrace) : transverseProjection t (traceStructure u) = transverseStructure t (transverseProjection t u) := by
  apply Subtype.ext
  rw [coe_transverseProjection, coe_transverseStructure, coe_transverseProjection, proj_traceStructure, traceStructure_apply, TangentialFiber.a_diag, TangentialFiber.a_diag, complexifiedStructure_mk]

@[simp] theorem TangentialTrace.w_traceStructure (t : TorusAngles) (u : TangentialTrace) : spinorProjection t (traceStructure u) = spinorStructure t (spinorProjection t u) := by
  apply Subtype.ext
  rw [coe_spinorProjection, coe_spinorStructure, coe_spinorProjection, proj_traceStructure, traceStructure_apply, TangentialFiber.v_diag]

/-! ## Parallel gauge transformations

Evaluation at zero identifies parallel infinitesimal gauge transformations with
the Lie algebra of the connected centralizer. It obviously commutes with J at zero;
stability of the whole parallel space follows from commutation with the gradient.
-/

private theorem eval_para_dLie (t : TorusAngles) (ξ : CentralizerAlgebra t.roots) :
    Modes.eval ((parallelInclusion t).dLie ξ) 0 = ξ := by
  have h : (GaugeTrace.groupEvaluation _ 0).comp (parallelInclusion t) = CentralizerGroup.sub t.roots :=
    SmoothGroupHom.ext fun k => (parallelInclusion_eval t k 0).trans (parallelGauge_zero _ _)
  have := congrArg (fun f => SmoothGroupHom.dLie f ξ) h
  rw [SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply, GaugeTrace.evalG_dLie_apply,
    CentralizerGroup.dLie_sub] at this
  exact this

theorem para_centralizerStructure (t : TorusAngles) (ξ : CentralizerAlgebra t.roots) :
    (parallelInclusion t).dLie (centralizerStructure _ ξ) = gaugeTraceStructure ((parallelInclusion t).dLie ξ) := by
  have hv : traceGaugeAction.velocity (referenceTrace t) ((parallelInclusion t).dLie ξ) = 0 := by
    change (parallelInclusion t).dLie ξ ∈ (traceGaugeAction.velocity (referenceTrace t)).ker
    rw [← parallelInclusion_range_dLie]
    exact ⟨ξ, rfl⟩
  have hr : gaugeTraceStructure ((parallelInclusion t).dLie ξ) ∈ (parallelInclusion t).dLie.range := by
    rw [parallelInclusion_range_dLie]
    change traceGaugeAction.velocity (referenceTrace t) _ = 0
    rw [vel_gaugeTraceStructure, hv, map_zero]
  obtain ⟨η, hη⟩ := hr
  change CentralizerAlgebra t.roots at η
  change (parallelInclusion t).dLie η = _ at hη
  have he : centralizerStructure _ ξ = η := by
    apply Subtype.ext
    rw [coe_centralizerStructure, ← eval_para_dLie t η, hη, eval_gaugeTraceStructure, eval_para_dLie]
  rw [he, hη]

theorem incl_centralizerStructure {s s' : Finset (Fin 3)} (h : s ⊆ s') (ξ : CentralizerAlgebra s) :
    (CentralizerGroup.incl h).dLie (centralizerStructure _ ξ) = centralizerStructure _ ((CentralizerGroup.incl h).dLie ξ) := by
  rw [CentralizerGroup.dLie_incl]
  apply Subtype.ext
  rw [coe_centralizerStructure]
  exact coe_centralizerStructure s ξ

theorem paraT_centralizerStructure (ξ : CentralizerAlgebra ∅) :
    torusInclusion.dLie (centralizerStructure _ ξ) = gaugeTraceStructure (torusInclusion.dLie ξ) := by
  rw [← show (parallelInclusion 0).comp (CentralizerGroup.incl (Finset.empty_subset _)) = torusInclusion
      from SmoothGroupHom.ext (parallelInclusion_incl 0)]
  rw [SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    incl_centralizerStructure, para_centralizerStructure]

/-! ## Selected combinations for boundary tests -/

namespace ChamberDegree

abbrev weakStructure (t : TorusAngles) : ComplexStructure (WeakBoundaryTarget t) :=
  (negativeStructure t).prod ((longitudinalStructure t).prod (axialStructure t))

@[simp] theorem weakStructure_apply (t : TorusAngles) (v : WeakBoundaryTarget t) :
    weakStructure t v = (negativeStructure t v.1, longitudinalStructure t v.2.1, axialStructure t v.2.2) := by simp [weakStructure]

theorem weakLin_traceStructure (t : TorusAngles) (u : TangentialTrace) : weakLin t
    (traceStructure u) = weakStructure t (weakLin t u) := by
  simp

theorem weakIncl_weakStructure (t : TorusAngles) (v : WeakBoundaryTarget t) :
    weakIncl t (weakStructure t v) = traceStructure (weakIncl t v) := by
  apply TangentialTrace.ext_split t <;> simp

end ChamberDegree

namespace Cigar

abbrev incomingStructure (t : TorusAngles) : ComplexStructure (IncomingTrace t) :=
  (positiveStructure t).prod ((longitudinalStructure t).prod (transverseStructure t))

@[simp] theorem incomingStructure_apply (t : TorusAngles) (v : IncomingTrace t) :
    incomingStructure t v = (positiveStructure t v.1, longitudinalStructure t v.2.1, transverseStructure t v.2.2) := by simp [incomingStructure]

theorem proj_traceStructure (t : TorusAngles) (u : TangentialTrace) : proj t
    (traceStructure u) = incomingStructure t (proj t u) := by
  simp

theorem incl_incomingStructure (t : TorusAngles) (v : IncomingTrace t) :
    incl t (incomingStructure t v) = traceStructure (incl t v) := by
  apply TangentialTrace.ext_split t <;> simp

end Cigar

end Yamabe.TorusCap

end

end OAI
