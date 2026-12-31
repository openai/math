module

public import OAI.NumberTheory.Langlands.CostWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankPP.Window

open ArithmeticIntersections.Packet

variable {R : Type} [CommRing R] [LinearOrder R] {S : RawSpace R}

/-- Specialization intersection identity for rectangles on disjoint supports. -/
def Rect (W : S.Window) : Prop :=
  ∀ {a b} (p : S.pred a) (q : S.pred b), Apart p q →
    W.sp (S.rect p q) = W.dst.rect (W.sp p) (W.sp q)

end OAI.NumberTheory.Langlands.RankPP.Window
