module

public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds

local notation "EndL" V:max => V →L[ℝ] V

variable {X E V : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [TopologicalSpace X] [Space X] [Model X E]
variable {p : ℕ}

/-- Covariant exterior derivative. The pointwise formula is the ordinary
exterior derivative (coefficients in the frame locally indexed by x)
plus connection-action wedge. -/
def Bundle.covariantExteriorWithin (P : VectorBundle X V) (A : X → E →L[ℝ] EndL V)
    (α : Form X V p) (s : Set X) :
    Form X V (p + 1) :=
  fun x =>
    exteriorDerivativeWithin (fun y => Alternating.map (P.frame x y).symm (α y)) s x +
      Alternating.castDegree (Nat.add_comm 1 p)
        (Alternating.wedge (ContinuousLinearMap.id ℝ (V →L[ℝ] V))
          (Alternating.of1 (A x)) (α x))

abbrev Bundle.covariantExterior (P : VectorBundle X V) (A : X → E →L[ℝ] EndL V) (α : Form X V p) :=
  P.covariantExteriorWithin A α Set.univ

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Connection induced on alternating tensors. In frame coordinates: act in the
output and subtract the action at the input. -/
def VectorConnection.alt (A : X → E →L[ℝ] EndL U) (B : X → E →L[ℝ] EndL V) (p : ℕ) :
    X → E →L[ℝ] EndL (Alternating U V p) :=
  let op : EndL U →L[ℝ] EndL (Alternating U V p) :=
    fderiv ℝ (Alternating.pullL (V := V) (n := p)) (ContinuousLinearMap.id ℝ U)
  fun x => Alternating.mapL ∘L (B x) - op ∘L (A x)

end Yamabe.Manifolds

end

end

end OAI
