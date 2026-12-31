module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Tells.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Glimmer
public import OAI.NumberTheory.Langlands.LatticeModifications.CenterWarp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Gilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex.Cord

/-!
# Package of geometric inputs to charging at a polygon center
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

open MvPolynomial

variable (c : S.Center)

/-- Standard-fiber integral of a tint polynomial. -/
def readTint (p : c.TintPoly) : ℚ :=
  let r := (c.a.mossOrient R.p R.k).integral (c.a.dye R.p R.k (c.a.mossTile R.p R.k) p)
  ptDeg R.k (r.eval (ptClass R.k))

variable [ChartChow R.k] [ReelBase R] [ReelLegend R]

open Classical in
structure Radium (ℓ₀ : ℕ) where
  B : S.Batan
  P : c.Codex
  tips : (P.form B).Tips c.tileDim
  z : MvPolynomial S.Panel ℚ →ₗ[ℚ] ℝ
  lead (ls : List S.Panel) : ls.length = c.tileDim →
    z (ls.map X).prod = (P.form B).lead c.a.dim (ls.map Regalia.kronecker)
  read (p e) : z (c.tensor p e) =
    if e = c.profile.dim then (c.readTint p : ℝ) else 0
  warp [NoAux S] : c.ermine.Warp c.a.dim (P.form B) c.a.selfScalar
  witness {a : ℕ} (ζ : Postmark R.p R.k R.n R.σ a)
    {x : S.Scroll c.i a} {i : ℕ} (hx : x.HasDegree ((i : ℤ) - wordDim c.profile.word)) :
    ∃ p, c.Witness ζ x p ∧ p.IsHomogeneous i ∧
      (i = c.a.dim → p = c.a.tear ζ x • c.a.normal X 0)
  stitch {a : ℕ} {ζ : Postmark R.p R.k R.n R.σ a}
    {x : S.Scroll c.i a} {p} (hp : c.Witness ζ x p) (g) :
    c.readTint (p * g) = ζ.weight (bounded.act (Corr.transpose (c.a.imprint R.p R.k g)) x)
  latch (T : Trait S) (n : ℕ+) : T.Clips n → c.Latch T n
  height (T n h) : ℓ₀ ≤ (latch T n h).level
  tells (T n h) : (latch T n h).Tells
  bank (T n h) : (latch T n h).Bank (1/4)
  gilt (T n h) : Nonempty ((latch T n h).Gilt P)
  glimmer (T n h) : (latch T n h).Glimmer

variable (R)

/-- Every positive mosaic-incidence shape admits the package. -/
class RadiumAPI : Prop where
  nonempty {S : Shape R} (c : S.Center) (ℓ₀ : ℕ) : Nonempty (c.Radium ℓ₀)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
