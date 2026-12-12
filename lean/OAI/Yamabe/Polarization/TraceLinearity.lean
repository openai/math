module

public import OAI.Yamabe.TorusCap.BoundaryGaugeProblem
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.Polarization.GaugeSymbol
public import OAI.Yamabe.Polarization.GluingData
public import OAI.Yamabe.TorusCap.TracePolarization
public import OAI.Yamabe.TorusCap.ComplexBoundaryProblem
import OAI.Yamabe.Polarization.FrameChange
import OAI.Yamabe.TorusCap.Boundary.CollarTrace
import OAI.Yamabe.TorusCap.Boundary.CollarGaugeTrace
import OAI.Yamabe.Gauge.FramedTrace
import Mathlib.Analysis.Calculus.FDeriv.Affine

/-!
A polarization standard along the seam intertwines the derivatives of the configuration and
gauge trace maps.
-/

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 512
open scoped Yamabe.NormedInstances

namespace Yamabe.Polarization.StandardOnSeam
open Manifolds Sobolev Monopole Gauge Index.GaugeSign TorusCap Boundary.Collar

sobModels X E
variable [CompactSpace X]
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} [Fact (B.bundle.Regular ⊤)]
variable {p : X → SymbolAction} {q : Equation X}

section

variable (hp : StandardOnSeam t B p) (h : CollarCompatible t B q)
include h

public theorem gaugeTrace_commutes (ξ : B.bundle.gaugeAlgebraBundle.SobolevSections (gaugeOrder+2)) :
    (collarProblem t B q).gaugeTrace.dLie (hp.toIsPolarization.gaugeStructure _ ξ) = gaugeTraceStructure ((collarProblem t B q).gaugeTrace.dLie ξ) := by
  borelize X
  have hs (y) : reference = changeFrame (B.frame (0,y))⁻¹ (p (t.centralSlice y)) := by rw [hp.seam, changeFrame_inv]
  change (gaugeTrace t B (gaugeOrder+2)).dLie _ = gaugeTraceStructure ((gaugeTrace t B (gaugeOrder+2)).dLie _)
  rw [dLie_gaugeTrace h.tube h.bundle]
  refine Boundary.Trace.ext_eval fun y => ?_
  rw [eval_gaugeTraceStructure, lieTrace_eval h.tube h.bundle, lieTrace_eval h.tube h.bundle,
      funext (hp.toIsPolarization.gaugeStructure_apply ξ)]
  have e := adGauge_of_changeFrame (hs y) (ξ (t.centralSlice y))
  rw [map_inv] at e
  exact e

omit h in
private theorem configurationTrace_derivative (x u : ConfigurationSpace B.bundle (gaugeOrder+1)) :
    fderiv ℝ (collarProblem t B q).traceMap x u = TangentialTrace.coeTrace.symm (variationTrace t B (gaugeOrder+1) u) := by
  exact DFunLike.congr_fun
    (TangentialTrace.coeTrace.symm.hasFDerivAt.comp x (configurationTrace t B _).hasFDerivAt).fderiv u

public theorem configurationTrace_commutes (x u : ConfigurationSpace B.bundle (gaugeOrder+1)) :
    fderiv ℝ (collarProblem t B q).traceMap x (hp.toIsPolarization.fieldStructure _ u) = traceStructure (fderiv ℝ (collarProblem t B q).traceMap x u) := by
  borelize X
  have hs (y) : reference = changeFrame (B.frame (0,y))⁻¹ (p (t.centralSlice y)) := by rw [hp.seam, changeFrame_inv]
  rw [configurationTrace_derivative, configurationTrace_derivative]
  refine TangentialTrace.ext fun y => ?_
  rw [traceStructure_apply, TangentialTrace.coeTrace_symm_apply, TangentialTrace.coeTrace_symm_apply, h.variationTrace_eval, h.variationTrace_eval,
      funext (hp.toIsPolarization.fieldStructure_apply u)]
  unfold variationPointwiseTrace variationLocal
  simp only [Function.comp_apply]
  apply TangentialFiber.ext
  · intro i
    rw [TangentialFiber.a_diag, pack_a, pack_a]
    exact adGauge_of_changeFrame (hs y)
      ((u (t.centralSlice y)).1 (diffWithin t.embedding t.domain (0,y) (0,Hexagonal.e i)))
  · rw [TangentialFiber.v_diag, pack_v, pack_v]
    exact pos_of_changeFrame (hs y) (u (t.centralSlice y)).2

end

/-- J-data induced by a polarization standard at the seam. -/
public abbrev collarComplexData (hp : StandardOnSeam t B p) (h : CollarCompatible t B q) :
    (collarProblem t B q).ComplexData gaugeTraceStructure traceStructure where
  gaugeStructure := hp.toIsPolarization.gaugeStructure _
  fieldStructure := hp.toIsPolarization.fieldStructure _
  equationStructure := hp.toIsPolarization.equationStructure _
  symbol := hp.toIsPolarization.equation_complex_symbol h.validEquation _
  gaugeTrace_commutes := hp.gaugeTrace_commutes h
  trace_commutes := hp.configurationTrace_commutes h

end Yamabe.Polarization.StandardOnSeam

end

end OAI
