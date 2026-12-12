module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.FiniteProduct

/-!
Registers of slots as products of coordinate registers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Register
open Growth

variable {ι J : Type} [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ} [Finite J]

/-- Coordinate registers to a slot register. -/
def lineup (x : J → Register B n Unit) : Register B n J :=
  LimitState.relabel (fun _ => (ComplexDigits.singles ..).symm.toEquiv) (LimitState.packPi x)

/-- Arbitrary blocks of coordinate registers. -/
def deck {α : J → Type} [∀ j, Finite (α j)]
    (x : ∀ j, Register B n (α j)) : Register B n (Sigma α) :=
  LimitState.relabel (fun _ => (ComplexDigits.sigma ..).symm.toEquiv) (LimitState.packPi x)

end OAI.NumberTheory.Transcendence.Schanuel.Register
