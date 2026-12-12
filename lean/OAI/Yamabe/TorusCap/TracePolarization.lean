module

public import OAI.Yamabe.ComplexStructures
public import OAI.Yamabe.Monopole.AdjointPolarization
public import OAI.Yamabe.Monopole.SpinorPolarization
public import OAI.Yamabe.TorusCap.BoundaryGauge.Action
public import OAI.Yamabe.TorusCap.BoundaryFieldFiber

/-!
Pointwise complex structures on the tangential boundary fields and infinitesimal boundary
gauges.
-/

namespace OAI

public noncomputable section
namespace Yamabe.TorusCap
open Monopole Manifolds Sobolev Gauge

/-- Complex structure on tangential traces, independent of axial reference. -/
def traceStructure : ComplexStructure TangentialTrace where
  toCLM := TangentialTrace.map (TangentialFiber.diag GaugeAlgebra.referenceStructure Spinor.referenceStructure)
  sq u := by
    apply TangentialTrace.ext
    intro y
    apply TangentialFiber.ext <;> simp [GaugeAlgebra.referenceStructure_referenceStructure, Spinor.referenceStructure_referenceStructure]

theorem traceStructure_apply (u : TangentialTrace) (y : Tor3) :
    traceStructure u y = TangentialFiber.diag GaugeAlgebra.referenceStructure Spinor.referenceStructure (u y) :=
  TangentialTrace.map_apply _ _ _

/-- On the boundary gauge Lie algebra `Lie BoundaryGauges`. -/
def gaugeTraceStructure : ComplexStructure (Boundary.Trace (gaugeOrder + 2) GaugeAlgebra) where
  toCLM := Modes.map GaugeAlgebra.referenceStructure
  sq ξ := by
    apply Modes.eval_injective (Boundary.Trace.bound _)
    funext y
    rw [Boundary.Trace.eval_map_hi, Boundary.Trace.eval_map_hi, GaugeAlgebra.referenceStructure_referenceStructure, Boundary.Trace.eval_neg_hi]

theorem eval_gaugeTraceStructure (ξ : Boundary.Trace (gaugeOrder + 2) GaugeAlgebra) (y : Tor3) :
    (gaugeTraceStructure ξ).eval y = GaugeAlgebra.referenceStructure (ξ.eval y) :=
  Boundary.Trace.eval_map_hi _ _ _

end Yamabe.TorusCap

end

end OAI
