module

public import OAI.NumberTheory.Langlands.CatProd
public import OAI.NumberTheory.Langlands.PiCat

/-!
# Pointwise tensor in the plain ultraproduct
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open CategoryTheory.Langlands

open Filter
open scoped Ac

variable {I : Type*} (U : UFrame I) (C : I → Ac)

section

variable [∀ i, SemTensor (C i)]

instance : SemTensor (U.prodCat C) where
  tObj X Y := U.prodObj C fun i => X.atU i ⊗ₒ Y.atU i
  tMap {X X' Y Y'} f g := U.map₂
    (fun i (a : Mor (X.atU i) (X'.atU i)) (b : Mor (Y.atU i) (Y'.atU i)) => a ⊗ₐ b) f g
  tAssoc X Y Z := U.prodIso _ _ fun i => tAssoc (X.atU i) (Y.atU i) (Z.atU i)
  tBraid X Y := U.prodIso _ _ fun i => tBraid (X.atU i) (Y.atU i)
  tMap_aid X Y := U.cls_eq.mpr (Eventually.of_forall fun i => tMap_aid (X.atU i) (Y.atU i))
  tMap_seq f f' g g' := by
    obtain ⟨a, rfl⟩ := U.arrow_surjective _ _ f
    obtain ⟨b, rfl⟩ := U.arrow_surjective _ _ f'
    obtain ⟨c, rfl⟩ := U.arrow_surjective _ _ g
    obtain ⟨d, rfl⟩ := U.arrow_surjective _ _ g'
    exact U.cls_eq.mpr (Eventually.of_forall fun i => tMap_seq (a i) (b i) (c i) (d i))
  add_tMap f f' g := by
    obtain ⟨a, rfl⟩ := U.arrow_surjective _ _ f
    obtain ⟨b, rfl⟩ := U.arrow_surjective _ _ f'
    obtain ⟨c, rfl⟩ := U.arrow_surjective _ _ g
    exact U.cls_eq.mpr (Eventually.of_forall fun i => add_tMap (a i) (b i) (c i))
  tMap_add f g g' := by
    obtain ⟨a, rfl⟩ := U.arrow_surjective _ _ f
    obtain ⟨b, rfl⟩ := U.arrow_surjective _ _ g
    obtain ⟨c, rfl⟩ := U.arrow_surjective _ _ g'
    exact U.cls_eq.mpr (Eventually.of_forall fun i => tMap_add (a i) (b i) (c i))
  tAssoc_nat f g h := by
    obtain ⟨a, rfl⟩ := U.arrow_surjective _ _ f
    obtain ⟨b, rfl⟩ := U.arrow_surjective _ _ g
    obtain ⟨c, rfl⟩ := U.arrow_surjective _ _ h
    exact U.cls_eq.mpr (Eventually.of_forall fun i => tAssoc_nat (a i) (b i) (c i))
  tBraid_nat f g := by
    obtain ⟨a, rfl⟩ := U.arrow_surjective _ _ f
    obtain ⟨b, rfl⟩ := U.arrow_surjective _ _ g
    exact U.cls_eq.mpr (Eventually.of_forall fun i => tBraid_nat (a i) (b i))
  tPentagon W X Y Z :=
    U.cls_eq.mpr (Eventually.of_forall fun i => tPentagon (W.atU i) (X.atU i) (Y.atU i) (Z.atU i))
  tSymmetry X Y :=
    U.cls_eq.mpr (Eventually.of_forall fun i => tSymmetry (X.atU i) (Y.atU i))
  tHexagon X Y Z :=
    U.cls_eq.mpr (Eventually.of_forall fun i => tHexagon (X.atU i) (Y.atU i) (Z.atU i))

@[instance_reducible]
def prodQST : STFun (Ac.pi C) (U.prodCat C) where
  toAF := U.prodQ C
  mul _ _ := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl

variable {C}
variable (X X' Y Y' Z : U.prodCat C)

@[simp] theorem tObj_atU (i : I) :
    (X ⊗ₒ Y).atU i = X.atU i ⊗ₒ Y.atU i := rfl

theorem arrow_tensor (f : ∀ i, Mor (X.atU i) (X'.atU i))
    (g : ∀ i, Mor (Y.atU i) (Y'.atU i)) :
    U.arrow (X ⊗ₒ Y) (X' ⊗ₒ Y') (fun i => f i ⊗ₐ g i) =
      U.arrow X X' f ⊗ₐ U.arrow Y Y' g := rfl

theorem atU_tensor {X X' Y Y' : U.prodCat C} (f : Mor X X') (g : Mor Y Y') :
    ∀ᶠ i in U.f, (f ⊗ₐ g).atU i = f.atU i ⊗ₐ g.atU i :=
  U.atU_of_arrow ((U.arrow_tensor X X' Y Y' f.atU g.atU).trans (by rw [arrow_atU, arrow_atU]))

theorem tAssoc_eq_prodIso :
    tAssoc X Y Z =
      U.prodIso _ _ (fun i => tAssoc (X.atU i) (Y.atU i) (Z.atU i)) := rfl

theorem tBraid_eq_prodIso :
    tBraid X Y = U.prodIso _ _ (fun i => tBraid (X.atU i) (Y.atU i)) := rfl

end

variable [∀ i, Tensor (C i)]

instance : Tensor (U.prodCat C) where
  tUnit := U.prodObj C fun i => tUnit (C i)
  tLUnit X := U.prodIso _ _ fun i => tLUnit (X.atU i)
  tRUnit X := U.prodIso _ _ fun i => tRUnit (X.atU i)
  tLUnit_nat f := by
    obtain ⟨a, rfl⟩ := U.arrow_surjective _ _ f
    exact U.cls_eq.mpr (Eventually.of_forall fun i => tLUnit_nat (a i))
  tRUnit_nat f := by
    obtain ⟨a, rfl⟩ := U.arrow_surjective _ _ f
    exact U.cls_eq.mpr (Eventually.of_forall fun i => tRUnit_nat (a i))
  tTriangle X Y :=
    U.cls_eq.mpr (Eventually.of_forall fun i => tTriangle (X.atU i) (Y.atU i))

@[instance_reducible]
def prodQT : TFun (Ac.pi C) (U.prodCat C) where
  toSTFun := U.prodQST C
  unit := IsoA.refl _
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

@[simp] theorem tUnit_atU (i : I) :
    (tUnit (U.prodCat C)).atU i = tUnit (C i) := rfl

variable {C} (X : U.prodCat C)

theorem tLUnit_eq_prodIso :
    tLUnit X = U.prodIso _ _ (fun i => tLUnit (X.atU i)) := rfl

theorem tRUnit_eq_prodIso :
    tRUnit X = U.prodIso _ _ (fun i => tRUnit (X.atU i)) := rfl

end OAI.NumberTheory.Langlands.UFrame
