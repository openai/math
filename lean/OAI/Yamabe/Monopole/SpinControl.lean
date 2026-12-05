module
public import OAI.Yamabe.Monopole.QuarticBoundsDef
public import OAI.Yamabe.Manifolds.Solder.FrameConnection
public import OAI.Yamabe.Monopole.SpinAxes

namespace OAI

@[expose] public section
noncomputable section
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances RealInnerProductSpace Topology
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole.Equation

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (P : Bundle X SO4) (θ : Solder X E4) (α : Connection X SO4)

/-- Positive-spin projection of the connection difference with Levi-Civita,
in the solder frame. -/
def spinDifference (x : X) : E4 →L[ℝ] ImaginaryQuaternion :=
  ContinuousLinearMap.fst ℝ ImaginaryQuaternion ImaginaryQuaternion ∘L (α x - θ.leviCivita P x) ∘L (θ x).inverse

/-- Positive-spin projection of curvature, in the solder frame. -/
def spinCurvature (x : X) : Alternating E4 ImaginaryQuaternion 2 :=
  Alternating.map (ContinuousLinearMap.fst ℝ ImaginaryQuaternion ImaginaryQuaternion) (Alternating.pull (θ x).inverse (P.curvature α x))

/-- Bounds on positive-spin components sufficient for Weitzenböck estimates:
bounded perturbation of the connection, scalar contribution to curvature
bounded below.

More precisely we allow a decomposition of the positive-spin curvature
as a bounded tensor plus a scalar multiple of the Levi-Civita one, such
that this multiple of the scalar curvature is bounded below.
Taking multiplier 0 or 1 allows a bound on positive-spin curvature, or
the Levi-Civita case with lower scalar curvature bound, respectively.
Intermediate multipliers help with interpolating between connections.
-/
structure SpinControl (P : Bundle X SO4) (θ : Solder X E4) (α : Connection X SO4)
    (C : ℝ) (x : X) : Prop where
  diff : ‖spinDifference P θ α x‖ ≤ C
  scalar : ∃ r : ℝ, -C ≤ r * θ.metric.scalar x ∧
    ‖spinCurvature P θ α x - r • spinCurvature P θ (θ.leviCivita P) x‖ ≤ C

/-- Equational bounds for the spinor maximum estimate. -/
structure ControlAt (q : Equation X) (P : Bundle X SO4) (C : ℝ) (x : X) : Prop where
  spin : SpinControl P q.solderForm q.rotationConnection C x
  quartic : q.Coercive C x

end Yamabe.Monopole.Equation

end

end

end OAI
