module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.PlumeGala
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAPI

/-!
# Festival invitations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG AG.Space

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)] [Orientation R.k]
  [MarkActionLaws R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [TileOrientation R.p R.k R.n R.E] [WTProgram R] [ChartChow R.k]

/-- All Festivals. Users can pin *any* proper fitting chart and *any* certified
expression for the graph; these inputs are also supplied. -/
structure Parade (S : Shape R) (r : Reservoir) : Prop where
  bare [S.NoAux] : S.BareParade r
  chart (c : S.Center) (z : c.Quill) : ∃ s : c.Pavilion, z.Fits s ∧ s.Proper
  graph (c : S.Center) (z : c.Quill) : ∃ q, c.Spec z q
  marker (c : S.Center) (z : c.Quill) (s : c.Pavilion) (q : c.Ink) :
    z.Fits s → s.Proper → c.Spec z q →
    ∃ g : c.Jamboree z s q, g.flare.Festival r

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
