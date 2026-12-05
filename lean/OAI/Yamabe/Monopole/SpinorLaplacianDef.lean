module
public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Monopole.Equation
public import OAI.Yamabe.Monopole.ConfigurationFiber

namespace OAI

@[expose] public section
noncomputable section
open Yamabe.Manifolds
open Filter
open scoped Yamabe.NormedInstances RealInnerProductSpace Topology
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole.Equation

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (q : Equation X)

/-- Scalar Laplacian of squared spinor norm. -/
abbrev heat (z : Configuration X) := laplacian q.metric (fun x => ‖z.v x‖^2)

end Yamabe.Monopole.Equation

end

end

end OAI
