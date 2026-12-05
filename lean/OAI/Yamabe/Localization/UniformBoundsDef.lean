module

public import OAI.Yamabe.Localization.EquationConstructionDef
public import OAI.Yamabe.Monopole.SpinControl

namespace OAI

/-! Uniform equation bounds from geometry constants. -/

set_option autoImplicit false
@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace HybridGeometry

def IsControl (B C K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ (_ : 1 ≤ B) (_ : 1 ≤ C)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : MeasuredManifold.{0, 0} E) (b : HybridGeometry X) (o : Orientation X) (P : Bundle X SO4) (q : Equation X) (t : ℝ),
    P.Regular ⊤ → b.Regular o → b.Bound B C → b.AssociatedEquation o P q B t →
    ∀ x, q.ControlAt P K x ∧ q.Growth K x

/-- Chosen constant in maximum-principle equation estimates. -/
@[irreducible]
def controlConstant (B C : ℝ) : ℝ := Classical.epsilon (IsControl B C)

end HybridGeometry
end Yamabe.Localization

end

end OAI
