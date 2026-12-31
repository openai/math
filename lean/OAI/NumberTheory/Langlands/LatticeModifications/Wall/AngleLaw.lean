module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.WingOrd
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree

/-! Wing orientation and degree interfaces. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Shape

variable {R : Roster} (S : Shape R) (l : ℕ)

def loftOrigin : pt R.k ⟶ S.loft l :=
  (ptIso R.k).hom ≫ ofPoint loft.zero

def platformOrigin : pt R.k ⟶ S.Platform l :=
  (ptIso R.k).hom ≫ ofPoint Platform.zero

end Shape

open Shape

/-- Isolation API (independent of Chow). -/
class WingIsolation (R : Roster) : Prop where
  span {S : Shape R} (l k : ℕ) [NeZero l] [NeZero k]
      (x : S.FullMat (baseAlg R.k)) :
    IsolatedAt (spanWing k x) (S.loftOrigin l)
  glide {S : Shape R} (l k : ℕ) [NeZero l]
      (x : S.FullMat (baseAlg R.k)) :
    IsolatedAt (glide l k x l) (S.platformOrigin l)

/-- Behavior of the meadow orientation. -/
class MeadowLaw (G : Ground) [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] : Prop where
  meadow (ι : Type) [Fintype ι] :
    (G.meadowOp ι).Strong (-(Fintype.card ι : ℤ))

/-- Orientation law for raw coordinates at nonzero finite level,
including the degree-one wing formulas. -/
class AngleLaw (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] : Prop where
  meadow : MeadowLaw R.toGround
  isolation : WingIsolation R
  atlas (S : Shape R) (l : ℕ) [NeZero l] :
    (S.atlasOp l).Strong (-(Fintype.card (S.Full l) : ℤ))
  loft (S : Shape R) (l : ℕ) [NeZero l] :
    (S.loftOp l).Strong (-(Fintype.card (S.Wing l) : ℤ))
  platform (S : Shape R) (l : ℕ) [NeZero l] :
    (S.platformOp l).Strong (-(Fintype.card (S.Full l) : ℤ))
  reeds {S : Shape R} {l : ℕ} [NeZero l] (x : S.atlas l (baseAlg R.k)) :
    S.atlasOp l = R.chartOp _ (reeds x)
  wing_degree {S : Shape R} (l k : ℕ) [NeZero l] [NeZero k]
      (x : S.FullMat (baseAlg R.k)) :
    localDegree (spanWing k x) (S.loftOrigin l)
      ((S.loftOp l).eval (ptClass _))
      ((R.meadowOp _).eval (ptClass _)) = 1
  glide_degree {S : Shape R} (l k : ℕ) [NeZero l]
      (x : S.FullMat (baseAlg R.k)) :
    localDegree (Shape.glide l k x l) (S.platformOrigin l)
      ((S.platformOp l).eval (ptClass _))
      ((S.atlasOp l).eval (ptClass _)) = 1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
