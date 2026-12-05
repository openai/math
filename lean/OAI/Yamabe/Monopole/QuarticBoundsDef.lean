module
public import OAI.Yamabe.Monopole.Equation
public import OAI.Yamabe.Monopole.GaugeMoment

namespace OAI

@[expose] public section
noncomputable section
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances RealInnerProductSpace Topology
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole.Equation

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (q : Equation X)

/-- Coercive quartic lower bound on the curvature pairing,
parameterized by `C ≥ 1`. -/
def Coercive (C : ℝ) (x : X) : Prop :=
  ∀ v : Spinor, ‖v‖ ^ 4 ≤ C * ⟪q.prescription x v, Spinor.moment v⟫ + C ^ 2

/-- At-most quadratic growth of the curvature prescription. -/
def Growth (C : ℝ) (x : X) : Prop :=
  ∀ v : Spinor, ‖q.prescription x v‖ ≤ C * (1 + ‖v‖ ^ 2)

end Yamabe.Monopole.Equation

end

end

end OAI
