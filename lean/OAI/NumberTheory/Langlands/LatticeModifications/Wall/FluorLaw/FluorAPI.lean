module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Glimmer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Radiant

/-!
# The fluor law

Turning the universal ratio and the two wing maps into actual glimpse
readings of the decorated leg class.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable (R : Roster)
variable [ReelBase R]
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E] [ReelLegend R]
  [Good (pt R.k)]

class FluorLaw : Prop where
  glimmer {S : Shape R} {c : S.Center} {T : Trait S} {n : ℕ+} {L : c.Latch T n} :
    L.Radiant → L.Glimmer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
