module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Kite
public import OAI.NumberTheory.Langlands.AG.Wing.Lit

/-! # The calibrated initial cycle of a kite -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

class KiteReadyAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] : Prop where
  ready {W : Shape R} {T : Trait W} {ι : Type} {l : ℕ} {n : ℕ+} {K : Kite W ι l}
      (h : K.Good T n) :
    PreirreducibleSpace (Layer.plain W l).space.Pt ∧
    ∃ z, K.F.Ready (Nat.card (W.Full l)) z (n : ℕ) ∧
      Cy.eCut (W.clip l 1) z = Cy.push K.F.sp (Cy.fundPerf _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
