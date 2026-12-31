module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Marginal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Rel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Lens API after peeling

Marginal law (X-Lens), panes and cancellation. P8 §72.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Arith

variable {R : Arith} {K : Sky}

structure Closeup (S : Seat R K) (P : S.Peeler) : Prop extends S.PaneLaw where
  cancel : S.Cancel
  marginal {C F x} (hx : S.Read C F x)
      (hp : ∀ H, P.Rel H x x) :
    S.Marginal C F x

class CloseupAPI : Prop where
  closeup {R : Arith} {K : Sky} [Ambient R] [Full R] [Trimmed R]
      {S : Seat R K} {P : S.Peeler}
      (h : S.Valid) (hp : P.Valid) :
    S.Closeup P

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
