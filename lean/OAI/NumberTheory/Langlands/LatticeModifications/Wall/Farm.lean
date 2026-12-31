module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model

/-!
# A tier of vertical geometry

Abstract data for a family playing the role of a model with specified
special fiber. No geometric hypotheses built in. Allows more general
action groupoids than `Model`, for example a smooth enlargement of the
reframing group acting also on a projective factor.

On the special fiber specify how ordinary reframing arrows map into this
groupoid. Thus even though the stage allows more deformations horizontally,
intersection on the special fiber can be treated as for an ordinary
`Special`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG

variable {R : Roster} {S : Shape R}

structure Farm (O : Layer S) where
  space : Space R.k
  gd : GD space
  t : space ⟶ R.line
  invariant {A} (a : gd.arr A) : t.app (gd.tgt.app a) = t.app (gd.src.app a)
  special : Special O
  spIncl : special.space ⟶ space
  t_spIncl {A} (x : special.space A) : t.app (spIncl.app x) = (0 : R.Coord A)
  gdSp : GD.Map special.gd gd spIncl

def Model.farm {O : Layer S} {T : Trait S} (M : Model O T) : Farm O where
  space := M.space
  gd := M.gd
  t := M.map ≫ O.t
  invariant a := (congrArg _ (M.equivariant.act a.actor _ a.fits)).trans (O.t_lift ..)
  special := M.special
  spIncl := M.spIncl
  t_spIncl x := (congrArg _ x.2).trans x.val.2.property
  gdSp := M.equivariant_spIncl.map

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
