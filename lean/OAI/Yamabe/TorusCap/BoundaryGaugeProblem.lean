module

public import OAI.Yamabe.TorusCap.BoundaryGaugeTraceAction
public import OAI.Yamabe.TorusCap.Boundary.CollarTraceDefinitions
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Gauge.TraceHomomorphism
public import OAI.Yamabe.Gauge.MonopoleMap

namespace OAI

/-! Interior problem gauge problem with restriction to torus boundary. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
noncomputable section
namespace Yamabe.TorusCap
open Manifolds Monopole Gauge Sobolev Boundary.Collar
open scoped Yamabe.NormedInstances

sobModels X E
variable [CompactSpace X]

abbrev collarProblem (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    [Fact (B.bundle.Regular ⊤)] (q : Equation X) : InteriorProblem traceAction where
  GaugeGroup := SobolevGaugeGroup B.bundle (gaugeOrder+2)
  Configurations := ConfigurationSpace B.bundle (gaugeOrder+1)
  EquationSpace := OutputSpace B.bundle gaugeOrder
  action := configurationAction B.bundle (gaugeOrder+1)
  representation := outputRepresentation B.bundle gaugeOrder
  gaugeTrace := gaugeTrace t B (gaugeOrder+2)
  traceMap := fun x => TangentialTrace.coeTrace.symm (configurationTrace t B (gaugeOrder+1) x)
  equation := monopoleMap B.bundle q gaugeOrder

end Yamabe.TorusCap

end

end

end OAI
