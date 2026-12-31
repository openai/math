module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.CategoryTheory.Langlands.BiexactTensor
public import OAI.NumberTheory.Langlands.MonoidalStructure
public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.AF.SubquotDense

/-!
# Tensor realization API

Two theorems (as interfaces to keep dependencies small):

* `TensorRealization`: a predicate cylinder system with interchange induces
  a biexact tensor structure on its abelian realization.
* `TensorExtension`: lifts along cylinder-compatible homomorphisms are tensor functors.

Here the realizing functor is given, subquotient-dense, and the predicates are
identified with all subobjects along it, i.e. `F.pp`. The second theorem is formulated
to take the underlying lift (exact functor) as input, with cylinder compatibility only
on the generators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

universe u

/-- Realizing cylinders. -/
class TensorRealization : Prop where
  exists_tensor {C D : Ac.{u}} [Tensor C] [Abel D] {F : AF C D}
    (d : F.SubquotDense) (T : TensorPP F.pp.toRawPP) (i : T.Interchange) :
    ∃ (_ : Tensor D) (_ : TensorExact D) (m : F.Monoidal),
    ∀ (Y : C) {X : C} (p : Sb (F X)),
      T.cyl Y p = (m.mul X Y).hom.push ((tRight (F Y)).sub p)

/-- The cylinder operation on subobjects along a tensor functor. -/
def TFun.cylSb {C D : Ac} [Tensor C] [Tensor D] [Abel D] (F : TFun C D)
    (Y : C) {X : C} (p : Sb (F X)) : Sb (F (X ⊗ₒ Y)) :=
  (F.mul X Y).hom.push ((tRight (F Y)).sub p)

/-- Tensor compatibility of extensions. -/
class TensorExtension : Prop where
  monoidal {C D E : Ac.{u}} [Tensor C] [Tensor D] [Tensor E] [Abel D] [Abel E]
    [TensorExact D] [TensorExact E]
    (F : TFun C D) (G : TFun C E) (d : F.toAF.SubquotDense)
    {H : AF D E} (e : H.Exact) (a : AI (F.toAF.seq H) G.toAF)
    (hc : ∀ (Y : C) {X : C} (p : Sb (F X)),
      (a.app (X ⊗ₒ Y)).hom.push (H.sub (F.cylSb Y p)) =
        G.cylSb Y ((a.app X).hom.push (H.sub p))) :
    ∃ m : H.Monoidal,
      (∀ X Y,
        (m.mul (F X) (F Y)).hom ≫ₐ H.map (F.mul X Y).hom ≫ₐ (a.app (X ⊗ₒ Y)).hom =
          (a.app X).hom ⊗ₐ (a.app Y).hom ≫ₐ (G.mul X Y).hom) ∧
      m.unit.hom ≫ₐ H.map F.unit.hom ≫ₐ (a.app (tUnit C)).hom = G.unit.hom

end OAI.NumberTheory.Langlands
