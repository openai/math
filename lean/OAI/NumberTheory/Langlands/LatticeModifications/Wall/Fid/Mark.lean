module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.RecipeFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space MeasureTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {D : Setting R} {O : Layer S} {X : Space R.k}


variable {M : Farm O} {P : Payload R.k}

/-- Total space cycle orientation via coordinates at t ≠ 0:
on each étale chart contained there it's the pullback of
the parameter × atlas × payload class via the coordinates. -/
def Oriented (W : M.Skiff P) (θ : M.Current (S.dim + P.dim)) : Prop :=
  ∀ [NeZero O.level] {U : Space R.k} {u : U ⟶ M.space},
    PQPChart u → Set.range (ptMap (u ≫ W.base)) ⊆ O.generic →
    ECy.eval u θ =
      ((boxOp (Space.prod.isPullback _ _) O.totalWaterOp P.op).chain
        (flatOp (u ≫ W.coords))).eval (ptClass _)

/-- Claim about the mass entries of a crop.

They are integrals computed by the following recipe.

1. Start with the total space cycle oriented generically.
2. Intersect with t=0.
3. Take summand at specified top component.
4. Cut with supplied line classes. Compute calibrated degree by marking.
5. Divide by d! for d the effective dimension.
-/
structure Calibrated (C : Cadastre S) (r : Reading D O) (ν : D.Trace)
    (W : M.Skiff P) (z : M.Crop) : Prop where

  valid : W.Valid
  coords {U : Space R.k} {u : U ⟶ M.space} :
    PQPChart u → Set.range (ptMap (u ≫ W.base)) ⊆ O.generic →
    PQPChart (u ≫ W.coords)
  orientation : ∃! θ, Oriented W θ

  facts : RecipeFacts C r ν
  dim : z.dim = S.dim + P.dim
  present : Present (O.fdim z.dim) M.special.gd M.special.map

  tiled : M.special.gd.Tiled
  top (i) : ∃ x, ptMap M.spIncl x = (z.row i).center ∧ HasDim x (O.fdim z.dim)
  covers (x : M.special.space.Pt) : HasDim x (O.fdim z.dim) →
    ∃! i, ptMap M.spIncl x = (z.row i).center
  eval (i) (v : M.param.Touch) : v.center = (z.row i).center → v.eval = (z.row i).eval

  formula (i) (x : M.special.space.Pt) (hx : ptMap M.spIncl x = (z.row i).center)
    {θ} (hθ : Oriented W θ) (ls) (h : ls.length = z.dim) :
    Computes C r ν M.special.gd M.special.map
      (ECy.clip {x} (ECy.cap (eulerAt M.param.sec M.spIncl) (O.fdim z.dim) θ)) ls
      (z.dim.factorial * z.mass ls i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
