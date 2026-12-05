module

public import OAI.Yamabe.Monopole.AlmostKahlerDef
public import OAI.Yamabe.Monopole.RotationGroup

namespace OAI

/-! Pointwise adaptation to the twisted almost-Kähler sign-pair of two-forms. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Write a solder in frame r. -/
def inFrame (θ : E →L[ℝ] E4) (r : SO4) : E →L[ℝ] E4 :=
  SO4.mat r⁻¹ ∘L θ

/-- Adapted rotations. -/
def Adapted (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (r : SO4) : Prop :=
  omega (inFrame θ r) ∈ a.axis

/-- Choice of adaptation. -/
def adapt (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) : SO4 :=
  Classical.epsilon (a.Adapted θ)

/-- Compatibility of the twisted almost-Kähler axis with a solder. -/
structure Regular (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) : Prop where
  inv : θ.IsInvertible
  pair : ∃ r, a.axis = {omega (inFrame θ r), -omega (inFrame θ r)}

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI
