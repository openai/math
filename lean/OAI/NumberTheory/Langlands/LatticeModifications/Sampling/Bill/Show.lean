module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Billing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill
@[expose] public section

open AG Space Wall _root_.CategoryTheory MeasureTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel}
  {D : Setting R} {r : Reading D O} {d : ℕ} {H : Hasse s d}

/-- Local checkpoint: relay at a single terminal root. -/
def Lights (h : H.Proper (S.overhead O.level)) : Prop :=
  ∀ (x : RootPt Y.special R.home) (u : (H.step d).space R.home),
    (H.step d).inc.app u = x.pt →
    ∃ l : Lantern H, l.root = x ∧ 0 < l.credit ∧ ∀ z, Y.Wet s z →
      l.credit =
        S.wingNumber ((H.step d).inc ≫ Y.special.base) (h.harvest z) u

end
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill
