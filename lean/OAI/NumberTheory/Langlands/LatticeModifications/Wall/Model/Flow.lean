module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Bare

/-! # Bare transfer, also with a proper readout -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
open AG Space

variable {R : Roster} {S : Shape R} {T U : Trait S} {O O' : Layer S}
  {M : Model O T} {N : Model O' U}

def Map.delta (a : N.Map M)
    {Y : Space R.k} {g : M.special.space ⟶ Y} {b : Y ⟶ O.sp}
    (w : g ≫ b = M.special.map) :
    N.special.space ⟶ pb a.layer.sp b :=
  pb.lift N.special.map (a.special.map ≫ g) <| by
    rw [Category.assoc,w]; exact a.special.over.symm

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]

abbrev surge (N : Model O' U) : ECy N.special.space (O'.fdim S.dim) :=
  N.farm.deposit S.dim N.skiff.current

structure Map.Flow (a : N.Map M)
    {Y : Space R.k} {g : M.special.space ⟶ Y} {b : Y ⟶ O.sp}
    (w : g ≫ b = M.special.map) (β : Op (S.forget a.layer.le)) (y : ECy Y (O.fdim S.dim)) : Prop where
  proper : PQPProper (a.delta w)
  charted : Charted (pb a.layer.sp b)
  dim : DimLE (pb a.layer.sp b) (O'.fdim S.dim)
  push :
    ECy.push (a.delta w) N.surge =
      (a.layer.spTether β).app (pb.isPullback ..) _ y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
