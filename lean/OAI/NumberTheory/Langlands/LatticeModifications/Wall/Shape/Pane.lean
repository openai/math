module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTrim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glimpse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.LatticeModifications.Brick

/-!
# Pane prices on traffic (auxiliary seal as well as leg seal)

For use internally in the fluor proof; `PaneLaw` proved from Batan.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space _root_.CategoryTheory

variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def enamelPrice : S.Panel → A (S.uTrim 1)
  | ⟨i, .inl j⟩ => -A.pull (S.locate 1 i) (chain.H R.p R.k _ j)
  | ⟨i, .inr j⟩ => A.pull Space.prod.snd (S.auxHp ⟨i,j⟩)

class PaneLaw : Prop where
  pane (j : S.Panel) : ∃ L : ELine (S.traffic 1),
    c1 L.val = S.enamelPrice j ∧
      ∀ {l : ℕ∞} (h : S.Fits 1 l),
        (L.pull (S.runMap h)).cls = ((S.glimmerLine j).pull (S.forgetMap h.le)).cls

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
