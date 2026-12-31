module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patrol
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import OAI.NumberTheory.Langlands.AG.GD.Pixel
public import OAI.NumberTheory.Langlands.AG.Cup.API
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree

/-! # Calibration at a narrow root -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}

def IsTicket (r : Reading D O) (p : PlaqueRoot D.plaques) {Y : Special O}
    (x : RootPt Y (baseAlg R.k)) : Prop :=
  p.K = x.stabilizer ∧ D.plaques.extend p.S = x.event r

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k] [NeZero O.level]

/-- Bill per narrow root. -/
structure RootRate (r : Reading D O) (wt : PlaqueRoot D.plaques → ℝ)
    (μ : Cup.Degree O.spAct.gd (S.overhead O.level)) : Prop where
  valid : μ.Valid
  nonneg (p) : 0 ≤ wt p
  rate (Y : Special O) (hy : Charted Y.space)
    (s : Y.gd.Pixel)
    (hp : PQPProper (s.inc ≫ Y.map))
    (hd : DimLE s.space (S.overhead O.level))
    (hi : IsIrreducible s.set)
    (z : ECy s.space (S.overhead O.level))
    (x : RootPt Y (baseAlg R.k))
    (p : PlaqueRoot D.plaques) (ticket : IsTicket r p x)
    {U : Space R.k} (u : U ⟶ s.space) (hu : PQPChart u)
    (v : U (baseAlg R.k)) (hx : (u ≫ s.inc).app v = x.pt) :
    μ.cup.app s.gd (s.inc ≫ Y.map) [] z = wt p *
      localDegree
        (u ≫ s.inc ≫ Y.map ≫ O.spBase ≫ Shape.wing (x.badge.low O.level))
        ((ptIso _).hom ≫ ofPoint v)
        (ECy.eval u z)
        ((R.meadowOp _).eval (ptClass _))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
