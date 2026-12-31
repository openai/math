module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Codec
public import OAI.NumberTheory.Langlands.RowCore
public import OAI.NumberTheory.Langlands.Groupoid

/-! # Register functor -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Codec Codec.Implements

lemma gImpl {X Y : Lab kit} (f : X.Gate Y) : Implements (codec X) (codec Y) f (gate f) :=
  impl _ _ _

lemma mImpl (X Y : Lab kit) :
    Implements ((codec X).mul (codec Y)) (codec (X.prod Y)) _root_.id (joinIso X Y) :=
  impl _ _ _

lemma uImpl : Implements one (codec kit.unit) _root_.id emptyIso :=
  impl _ _ _

def reg : SGFun kit.groupoid (Row.core Wires) where
  obj := register
  map := gate
  mul := joinIso
  unit := emptyIso
  map_id X := (gImpl (.refl X)).unique (.id _)
  map_seq {X Y Z} f g :=
    (gImpl (X := X) (Y := Z) (.trans (B := Y) f g)).unique
      ((gImpl (X := X) (Y := Y) f).seq (gImpl (Y := Z) g))
  mul_nat {X X' Y Y'} f g :=
    let f : Lab.Gate X X' := f
    let g : Lab.Gate Y Y' := g
    (((gImpl f).tensor (gImpl g)).seq (mImpl X' Y')).unique
      ((mImpl X Y).seq (gImpl (f.prod g)))
  assoc X Y Z :=
    (((mImpl X Y).tensor (.id (codec Z))).seq
      ((mImpl _ Z).seq (gImpl (.assoc X Y Z)))).unique
      ((assoc _ _ _).seq (((Implements.id _).tensor (mImpl Y Z)).seq (mImpl X _)))
  braid X Y :=
    ((mImpl X Y).seq (gImpl (.swap X Y))).unique ((braid _ _).seq (mImpl Y X))
  lunit X :=
    ((uImpl.tensor (.id (codec X))).seq ((mImpl _ X).seq (gImpl (.unitProd X)))).unique (.left _)
  runit X :=
    (((Implements.id (codec X)).tensor uImpl).seq
      ((mImpl X _).seq (gImpl (.prodUnit X)))).unique (.right _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
