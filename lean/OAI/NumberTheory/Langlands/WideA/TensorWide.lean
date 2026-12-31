module

public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild
public import OAI.NumberTheory.Langlands.WideA.AbelWide

/-! # Tensor on wide additive subcategories -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WideA

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] (W : WideA C)

class TensorClosed (W : WideA C) : Prop where
  map : ∀ ⦃X X' Y Y'⦄ ⦃f : Mor X X'⦄ ⦃g : Mor Y Y'⦄, W.allows f → W.allows g →
    W.allows (f ⊗ₐ g)
  assoc : ∀ X Y Z, W.allows (tAssoc X Y Z).hom ∧ W.allows (tAssoc X Y Z).inv
  braid : ∀ X Y, W.allows (tBraid X Y).hom ∧ W.allows (tBraid X Y).inv
  lunit : ∀ X, W.allows (tLUnit X).hom ∧ W.allows (tLUnit X).inv
  runit : ∀ X, W.allows (tRUnit X).hom ∧ W.allows (tRUnit X).inv

variable [TensorClosed W]

instance : Tensor W.cat where
  tUnit := tUnit C
  tObj X Y := W.of (W.incl X ⊗ₒ W.incl Y)
  tMap f g := W.arrow (TensorClosed.map (W.allows_incl f) (W.allows_incl g))
  tMap_aid X Y := W.faithful (tMap_aid (W.incl X) (W.incl Y))
  tMap_seq f f' g g' := W.faithful (tMap_seq (W.incl.map f) (W.incl.map f')
    (W.incl.map g) (W.incl.map g'))
  add_tMap f f' g := W.faithful (add_tMap (W.incl.map f) (W.incl.map f') (W.incl.map g))
  tMap_add f g g' := W.faithful (tMap_add (W.incl.map f) (W.incl.map g) (W.incl.map g'))
  tAssoc X Y Z := W.iso (tAssoc (W.incl X) (W.incl Y) (W.incl Z)) (TensorClosed.assoc ..)
  tBraid X Y := W.iso (tBraid (W.incl X) (W.incl Y)) (TensorClosed.braid ..)
  tLUnit X := W.iso (tLUnit (W.incl X)) (TensorClosed.lunit ..)
  tRUnit X := W.iso (tRUnit (W.incl X)) (TensorClosed.runit ..)
  tAssoc_nat f g h := W.faithful (tAssoc_nat (W.incl.map f) (W.incl.map g) (W.incl.map h))
  tBraid_nat f g := W.faithful (tBraid_nat (W.incl.map f) (W.incl.map g))
  tPentagon V X Y Z := W.faithful (tPentagon (W.incl V) (W.incl X) (W.incl Y) (W.incl Z))
  tSymmetry X Y := W.faithful (tSymmetry (W.incl X) (W.incl Y))
  tHexagon X Y Z := W.faithful (tHexagon (W.incl X) (W.incl Y) (W.incl Z))
  tLUnit_nat f := W.faithful (tLUnit_nat (W.incl.map f))
  tRUnit_nat f := W.faithful (tRUnit_nat (W.incl.map f))
  tTriangle X Y := W.faithful (tTriangle (W.incl X) (W.incl Y))

def inclT : TFun W.cat C where
  toAF := W.incl
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

end OAI.NumberTheory.Langlands.WideA
