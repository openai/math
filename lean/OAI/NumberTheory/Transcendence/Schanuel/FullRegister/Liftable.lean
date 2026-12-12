module

public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Pairing
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Maxwell

/-!
# Plates liftable to Maxwell pad states

The macro calculus only needs *existence* of representing exact Maxwell
pad states, not a canonical lift or length comparisons on the pad.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.FullRegister

/-- A macro plate has an exact Maxwell lift to the micro pads (i.e. is paired
with a family of exact Maxwell states). Pairing asks just for scaled metric
proximity of representatives, as opposed to exact reconstruction. -/
def Liftable [StateSpace.Facts] [Microstates.Ready] {ι α : Type} {M : DigitScale ι} [Finite α]
    (x : FullRegister M α) : Prop :=
  ∃ z : M.Micro α, Pairs x z ∧ ∀ i, Microstates.Maxwell (z i)

end OAI.NumberTheory.Transcendence.Schanuel.FullRegister
