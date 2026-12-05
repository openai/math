module
public import OAI.Yamabe.TorusCap.BoundaryGauge.Action
public import OAI.Yamabe.TorusCap.InteriorProblem

namespace OAI

set_option autoImplicit false

public noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Filter Topology

/-- Concrete torus boundary data for relative degree problems. -/
abbrev traceAction : BoundaryAction where
  GaugeGroup := BoundaryGauges
  TraceSpace := TangentialTrace
  action := traceGaugeAction

end Yamabe.TorusCap

end

end OAI
