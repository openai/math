module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glimpse
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss
public import OAI.NumberTheory.Langlands.LatticeModifications.Decorate

/-!
# Glimpse at the latch, using decorated tile creation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]

variable (c : S.Center)

def Witness {a : ℕ} (z : Postmark R.p R.k R.n R.σ a)
    (x : S.Scroll c.i a) (p : c.TintPoly) : Prop :=
  c.a.Answer z x (c.a.dye R.p R.k (𝟙 _) p)

def dispatch (p : c.TintPoly) : S.Scroll c.i 0 :=
  bounded.act (c.a.imprint R.p R.k p) (Postmark.std ..).atom

variable {c} {T : Trait S} {n : ℕ+} [ReelBase R] [ReelLegend R]

abbrev Latch.Glimmer (L : c.Latch T n) : Prop :=
  L.Glimpse c.Witness c.dispatch

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
