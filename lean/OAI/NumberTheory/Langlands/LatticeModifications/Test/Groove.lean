module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore

/-!
# Packet zigzags

An enhancement to a rank rule: packets with a common label and both rank
one can be connected by a zigzag of arrows (not necessarily invertible
in the raw syntax!) made invertible in the stable tester, keeping label
and rank fixed throughout.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open _root_.CategoryTheory

variable {ι : Type} (S : Test ι)

def Groove (a b : S.Packet) : Prop :=
  S.label a = S.label b ∧ S.rank a = S.rank b ∧ ∃ f : a ⟶ b, IsIso (S.gen.map f)

def Grooved : Prop :=
  ∀ a b, S.label a = S.label b → S.rank a = 1 → S.rank b = 1 →
    Relation.EqvGen S.Groove a b

end OAI.NumberTheory.Langlands.LatticeModifications.Test

