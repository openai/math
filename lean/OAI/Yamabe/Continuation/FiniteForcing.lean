module
public import OAI.Yamabe.Continuation.EvaluatedProbes

namespace OAI

@[expose] public section
noncomputable section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Continuation.PerturbedEquations
open Manifolds Monopole ResolventProbe

variable {X : Type} [TopologicalSpace X] [Space X] [Model X (Rn 4)]
variable {P : Bundle X SO4} {L : Type} [Fintype L]

/-- The monopole operator perturbed by finitely many probe sources. -/
def perturb (g : L → Source P) (q : Equation X) (w : L → ℝ) (B : Bundle X SpinGaugeGroup)
    (c : Configuration X) :
    Output X :=
  q.operator B c + ∑ i, w i • (g i).eval q B c

end Yamabe.Continuation.PerturbedEquations

end

end

end OAI
