module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeRise

/-!
# Transfer of deposits from a bare model to a richer fibre.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

/-- Deposit transfer interface between any bare Model and any model with payload.

First cross the special-fibre model cost with the payload water. Then
carry this product along the special-fibre rise. This is equal to pushing the new
deposit to the resulting midpoint. No GD equivariance needed here. -/
class SlipstreamAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)] : Prop where
  room {P : Payload R.k} (hp : P.Valid) : Cup.Tether.Room (toPt P.space) (-P.dim)
  transfer {S : Shape R} {O O' : Layer S} {T : Trait S} {M : Model O T}
    {θ : M.farm.Current S.dim} {P : Payload R.k} {N : Farm O'} {W : N.Skiff P}
    (h : W.Valid) (hm : M.Valid) (hl : 0 < O.level)
    (hd : DimLE M.special.space (O.fdim S.dim))
    (hp : ECy.push M.map θ = O.streamWater)
    (f : O'.Map O) (he : f.e = 1)
    {β : Op (S.forget f.le)} (hb : S.RiseOp f.le β)
    (g : N.space ⟶ M.space) (hg : g ≫ M.map = W.base ≫ f.map)
    {Z K : Space R.k} {a : Z ⟶ M.special.space} {b : Z ⟶ P.space}
    (hr : Rect a b)
    {u : K ⟶ O'.sp} {v : K ⟶ Z} (s : IsPullback u v f.sp (a ≫ M.special.map))
    (gap : N.special.space ⟶ K)
    (layer : gap ≫ u = N.special.map)
    (space : gap ≫ v ≫ a ≫ M.spIncl = N.spIncl ≫ g)
    (view : gap ≫ v ≫ b = N.spIncl ≫ W.view) :
    PQPProper gap ∧ DimLE Z (O.fdim (S.dim + P.dim)) ∧ DimLE K (O'.fdim (S.dim + P.dim)) ∧
      ECy.push gap (N.deposit (S.dim + P.dim) W.current) =
        (f.spTether β).app s _
          (ECy.cap (P.op.base hr.flip) (O.fdim (S.dim + P.dim)) (M.farm.deposit S.dim θ))

alias Farm.Skiff.Valid.transfer := SlipstreamAPI.transfer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
