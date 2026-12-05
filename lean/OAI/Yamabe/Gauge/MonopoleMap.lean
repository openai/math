module
public import OAI.Yamabe.Gauge.Configuration
public import OAI.Yamabe.Monopole.Operator

namespace OAI

/-!
# Sobolev monopole equation

`Q B q m` is the nonlinear residual as a map of Sobolev spaces, of order `m+1` in the
input and order `m` in the output. See `OAI.Yamabe.Gauge.SobolevEquation` for smoothness, equivariance and
compact-perturbation results. Definitions can take junk values outside their valid domain.
-/

public noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge
open Yamabe.Manifolds Yamabe.Sobolev Yamabe.Monopole
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Monopole map on Sobolev configurations. -/
def monopoleMap (B : Bundle X SpinGaugeGroup) (q : Equation X) (m : ℕ)
    (x : ConfigurationSpace B (m+1)) : OutputSpace B m :=
  B.equationTarget.toSobolev m (q.operator B (configuration x))

omit [FiniteDimensional ℝ E] in
theorem Q_def (B : Bundle X SpinGaugeGroup) (q : Equation X) (m : ℕ)
    (x : ConfigurationSpace B (m+1)) :
    monopoleMap B q m x = B.equationTarget.toSobolev m (q.operator B (configuration x)) := by rfl

end Yamabe.Gauge

end

end OAI
