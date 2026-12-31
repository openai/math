module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Gala.Gala
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shutter

/-! # The ink Batan supplies Gala data -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E]
  (c : S.Center) {B : S.Batan}

lemma gala_ink (e : B.X = fun a => RA.of (chern (Shutter.H S a).obj 1)) :
    c.Gala B where
  leg i := by
    rw [e,chain.H,← A.pull_comp,← chern_pull (chain.panel.top ..).property]
    rfl
  aux i := by
    rw [e,fruit,← A.pull_comp,← A.pull_comp,hyperplane,
      ← chern_pull (Grass.hasRank_Q ..).isBundle]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
