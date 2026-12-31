module

public import OAI.NumberTheory.Langlands.WittFrobenius
public import OAI.NumberTheory.Langlands.BallMap

/-!
# Primitive Witt vectors
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]

/-- A primitive Witt vector has topologically nilpotent first component
and invertible second component. The first component may be zero. -/
def Primitive (ξ : WittVector p (unitBall K)) : Prop :=
  ‖ξ.coeff 0‖ < 1 ∧ ‖ξ.coeff 1‖ = 1

/-- Specification of the untilt attached to a primitive element. -/
structure UntiltModel (ξ : WittVector p (unitBall K)) where
  Carrier : Type
  [field : NormedField Carrier]
  [ultra : IsUltrametricDist Carrier]
  [complete : CompleteSpace Carrier]
  eval : WittVector p (unitBall K) →+* unitBall Carrier
  surj : Function.Surjective eval
  ker (x) : eval x = 0 ↔ ξ ∣ x
  teich (x) : ‖eval (WittVector.teichmuller p x)‖ = ‖x‖
  norm_p : ‖(p : Carrier)‖ = ‖ξ.coeff 0‖

end OAI.NumberTheory.Langlands.Witt
