module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare.Jets
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Blue

/-!
# Festival credentials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG AG.Space

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)] [Orientation R.k]
  [MarkActionLaws R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [TileOrientation R.p R.k R.n R.E] [WTProgram R] [ChartChow R.k]

/-- Credentials assembled by Plume. Usability restrictions only as in constituent fields. -/
structure Flare.Festival (f : S.Flare) (r : Reservoir) : Prop where
  tour : f.Tour
  jets : f.Jets
  ready : f.toBrocade.Ready r
  amber : f.Amber
  weave_homog : (f.base.ermine.weave f.graph).Homog f.m
  blue : ∃ k : f.base.Chronicle, k.Blue ∧ f.BlueAmber k

/-- Bare Festivals. The chronicle for the blue credential may be taken identical. -/
def BareParade (S : Shape R) [S.NoAux] (r : Reservoir) : Prop :=
  ∀ c : S.Center, ∃ k : c.Chronicle, k.Blue ∧ k.flare.BlueAmber k ∧ k.flare.Festival r

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
