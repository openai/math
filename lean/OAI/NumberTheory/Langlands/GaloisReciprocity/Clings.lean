module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Deck
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rel

/-!
# Decks and the peel relation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {F : Surface K S} {s : Side}

/-- All predicates carried into themselves under peel. -/
def SideDeck.Clings (D : SideDeck k b F s) (P : k.Peeler) : Prop :=
  ∀ H, ∀ {X A} (x : (F.slot X).Cut A), P.Rel H (D.read x) (D.read x)

theorem SideDeck.Clings.install {D : SideDeck k b F s} {P : k.Peeler}
    (h : D.Clings P) (l : F.Lenses) : (D.install l).Clings P :=
  h

def Deck.Clings (D : Deck k b F) (P : k.Peeler) : Prop :=
  ∀ s, (D s).Clings P

theorem Deck.Clings.install {D : Deck k b F} {P : k.Peeler}
    (h : D.Clings P) (l : F.Lenses) : (D.install l).Clings P :=
  h

end OAI.NumberTheory.Langlands.GaloisReciprocity
