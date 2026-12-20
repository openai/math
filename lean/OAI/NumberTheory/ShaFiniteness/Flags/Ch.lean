module

public import OAI.NumberTheory.ShaFiniteness.Flags.Meter

/-!
# Local chambers

Predicate that a flag is obtained by evaluating a chamber on a given set of addresses.
-/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

def Meter.Ch {X : Type*} [Flags X] (m : Meter X) (I : Set ℕ) (x : X) : Prop :=
  ∃ c : Chamber, c.On I ∧ m.eval c = x

end OAI.NumberTheory.ShaFiniteness
