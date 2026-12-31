module

public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.CategoryTheory.Langlands.BiexactTensor
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.AF.SubquotDense

/-!
## Tensor factorization criterion

A comparison TI on the outside of a square with subquotient-dense left edge
and faithful exact right edge factors through a diagonal if separated cutwise.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

universe u

class TensorFactorAPI : Prop where
  factor {B R Y V : Ac.{u}} [Tensor B]
      [Abel R] [Tensor R] [TensorExact R]
      [Abel Y] [Tensor Y] [TensorExact Y]
      [Abel V] [Tensor V]
      {F : TFun B R} {H : TFun B Y} {g : TFun R V} {s : TFun Y V}
      (d : F.SubquotDense) (eg : g.Exact) (es : s.Exact) (fs : s.Faithful)
      (i : TI (H.seq s) (F.seq g))
      (lift : ∀ {X} (U : Sb (F X)), ∃ U' : Sb (H X),
        (i.app X).hom.push (s.sub U') = g.sub U) :
      ∃ (j : TFun R Y) (a : TI H (F.seq j)) (b : TI (j.seq s) g),
        j.Exact ∧ ∀ X, s.map (a.app X).hom ≫ₐ (b.app (F X)).hom = (i.app X).hom

end OAI.NumberTheory.Langlands
