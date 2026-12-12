module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PacketSelection

/-!
Availability pin. Tail.PacketChoices for the actual Book and provenance.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open HodgeBounds

def LimitSupply : Prop :=
  ∃ (L : Leaf Empty) (U : Ultrafilter ℕ), Nonempty (PacketChoices L U)

end OAI.NumberTheory.Transcendence.PeriodBounds
