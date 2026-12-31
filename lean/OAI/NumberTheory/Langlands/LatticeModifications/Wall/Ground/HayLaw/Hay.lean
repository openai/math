module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import OAI.NumberTheory.Langlands.AG.TopAPI

/-!
# Positive meadow crossings
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Ground
variable (G : Ground) [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [ChartChow G.k]

/-- Top-dimensional cycles cross positively with the absolute affine orientation. -/
class HayLaw : Prop where
  hay (ι : Type) [Finite ι] {X Y : Space G.k} {a : Y ⟶ G.meadow ι} {b : Y ⟶ X}
      {f : X ⟶ pt G.k}
      (sq : IsPullback a b (toPt _) f)
      [Good X] [Good Y] (hx : PerfectQP X) (hy : PerfectQP Y)
      {n} (dx : DimLE X n) (dy : DimLE Y (n + Nat.card ι))
      (x : CH X) (hg : x ∈ grade X n)
      (pos : ∀ p : X.Pt, HasDim p n → 0 ≤ topCoeff X p x) :
    ∀ p : Y.Pt, HasDim p (n + Nat.card ι) →
      0 ≤ topCoeff Y p (((G.meadowOp ι).base sq).eval x)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
