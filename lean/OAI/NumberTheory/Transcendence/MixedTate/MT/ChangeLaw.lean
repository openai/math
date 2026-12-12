module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.KStage

/-! Interface for full faithfulness of change of field. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.MixedTate.MT
open DAgm

structure Change {k l : Type} [Field k] [Field l] (u : Sp l ⟶ Sp k) : Prop where
  range : Range k
  ff {A B} (a : IsMT A) (b : IsMT B) : FFAt (baseChange u) A B

class ChangeLaw : Prop where
  desc {k l : Type} [Field k] [Field l] [CharZero k]
    (u : Sp l ⟶ Sp k) (r : Range l) : Change u

end OAI.NumberTheory.Transcendence.MixedTate.MT
