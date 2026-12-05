module

public import OAI.Yamabe.Index.SymbolModel
public import OAI.Yamabe.RoundSphere.CanonicalBundlesDef
public import OAI.Yamabe.Manifolds.MeasuredManifold

namespace OAI

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Index.SymbolModel

open Manifolds Monopole RoundSphere

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
variable {P : Bundle X SO4}

/-- Equivalence via a pair of smoothly varying local intertwiners
`(a, b)` on the ball and `(a', b')` on the exterior. -/
def BundleEquivalence (m : SymbolModel E F) (n : SymbolModel G H) (sp : RoundGeometry P) : Prop :=
  ∃ (a : X → E ≃L[ℝ] G) (b : X → F ≃L[ℝ] H)
      (a' : X → E ≃L[ℝ] G) (b' : X → F ≃L[ℝ] H),
    SmoothOn ⊤ a sp.positiveChart.region ∧
    SmoothOn ⊤ b sp.positiveChart.region ∧
    SmoothOn ⊤ a' sp.negativeChart.region ∧
    SmoothOn ⊤ b' sp.negativeChart.region ∧
    (∀ x ∈ sp.positiveChart.region, m.Sym n (a x) (b x)) ∧
    (∀ x ∈ sp.negativeChart.region, m.Sym n (a' x) (b' x)) ∧
    (∀ x ∈ sp.positiveChart.region ∩ sp.negativeChart.region, ∀ v,
      n.sourceAction (sp.eqQuat x) (a x v) = a' x (m.sourceAction (sp.eqQuat x) v)) ∧
    (∀ x ∈ sp.positiveChart.region ∩ sp.negativeChart.region, ∀ v,
      n.targetAction (sp.eqQuat x) (b x v) = b' x (m.targetAction (sp.eqQuat x) v))

end Yamabe.Index.SymbolModel

end

end OAI
