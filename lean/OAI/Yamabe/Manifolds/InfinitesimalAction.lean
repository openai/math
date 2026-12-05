module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Monopole.SpinorAct

namespace OAI

/-! # Infinitesimal gauge action -/

@[expose] public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
noncomputable section

namespace Yamabe
open Monopole Manifolds

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tangent action by a gauge Lie algebra element. Sign for *left* gauge action. -/
def Manifolds.Bundle.actionDerivativeWithin (B : Bundle X SpinGaugeGroup) (ξ : X → GaugeAlgebra)
    (z : Configuration X) (s : Set X) : Configuration X :=
  Configuration.pair
    (-B.gaugeAlgebraBundle.covariantDerivativeWithin (Connection.ad AdjointGaugeGroup z.A) ξ s)
    (fun x => Spinor.act (ξ x) (z.v x))

abbrev Manifolds.Bundle.actionDerivative (B : Bundle X SpinGaugeGroup) (ξ : X → GaugeAlgebra)
    (z : Configuration X) : Configuration X :=
  B.actionDerivativeWithin ξ z Set.univ

end Yamabe

end

end

end OAI
