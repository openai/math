module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Brick
public import OAI.NumberTheory.Langlands.AG.EQCPic

/-! # Leg price on untrimmed traffic -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open _root_.CategoryTheory AG

variable {R : Roster} (S : Shape R)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

class LegSeal : Prop where
  line (i : R.I) (j : (S.profile i).Leg) : ∃ L : ELine (S.traffic 1),
    c1 L.val = A.pull (S.locate 1 i) (chain.H R.p R.k _ j) ∧
    ∀ {l : ℕ∞} (h : S.Fits 1 l),
      (L.pull (S.runMap h)).cls = ((S.panelLine ⟨i,.inl j⟩).pull (S.forgetMap h.le)).cls

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
