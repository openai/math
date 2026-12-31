module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Silver
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Tells.Beacon

/-!
# Silverparade interface for P5
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)] [Orientation R.k]
  [MarkActionLaws R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [TileOrientation R.p R.k R.n R.E] [WTProgram R] [ChartChow R.k]

def SilverParade (S : Shape R) [S.NoAux] (r : Reservoir) : Prop :=
  ∀ c : S.Center, ∃ k : c.Chronicle, k.Blue ∧ k.flare.BlueAmber k ∧ k.flare.Festival r ∧
    k.flare.Silver k ∧ k.market.aperture = 1/4 ∧ ∀ T n h, (k.latch T n h).Tells

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
