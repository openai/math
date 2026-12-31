module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.AcBasic

/-! Naturality of inverses, and iso form of tensor laws. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac} {X X' Y Y' Z Z' : C}

theorem IsoA.inv_natural {e : IsoA X Y} {e' : IsoA X' Y'} {f : Mor X X'} {g : Mor Y Y'}
    (h : f ≫ₐ e'.hom = e.hom ≫ₐ g) :
    g ≫ₐ e'.inv = e.inv ≫ₐ f := by
  rw [← e.hom_seq_eq_iff, ← Mor.seq_assoc, ← h]
  simp

section

variable [SemTensor C] [SemTensor D]

theorem tAssoc_inv_nat (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    f ⊗ₐ g ⊗ₐ h ≫ₐ (tAssoc _ _ _).inv = (tAssoc _ _ _).inv ≫ₐ (f ⊗ₐ g) ⊗ₐ h :=
  IsoA.inv_natural (tAssoc_nat f g h)

theorem tBraid_inv_nat (f : Mor X X') (g : Mor Y Y') :
    g ⊗ₐ f ≫ₐ (tBraid _ _).inv = (tBraid _ _).inv ≫ₐ f ⊗ₐ g :=
  IsoA.inv_natural (tBraid_nat f g)

theorem tBraid_inv (X Y : C) : (tBraid X Y).inv = (tBraid Y X).hom := by
  symm
  have := (tBraid X Y).hom_seq_eq_iff.mp (tSymmetry X Y)
  simpa only [Mor.seq_aid] using this

namespace IsoA

@[simp] theorem tensor_hom (f : IsoA X X') (g : IsoA Y Y') :
    (f.tensor g).hom = f.hom ⊗ₐ g.hom := rfl
@[simp] theorem tensor_inv (f : IsoA X X') (g : IsoA Y Y') :
    (f.tensor g).inv = f.inv ⊗ₐ g.inv := rfl

@[simp] theorem tensor_refl (X Y : C) : (refl X).tensor (refl Y) = refl _ :=
  ext (tMap_aid X Y)

theorem tensor_trans (f : IsoA X Y) (f' : IsoA Y Z) (g : IsoA X' Y') (g' : IsoA Y' Z') :
    (f.trans f').tensor (g.trans g') = (f.tensor g).trans (f'.tensor g') :=
  ext (tMap_seq f.hom f'.hom g.hom g'.hom)

end IsoA

end

namespace IsoA

scoped infixr:85 " ⊗ᵢₐ " => IsoA.tensor
scoped infixr:80 " ≫ᵢₐ " => IsoA.trans

end IsoA

open scoped IsoA

section

variable [SemTensor C] [SemTensor D]

theorem tPentagon_iso (W X Y Z : C) :
    tAssoc W X Y ⊗ᵢₐ .refl Z ≫ᵢₐ tAssoc W (X ⊗ₒ Y) Z ≫ᵢₐ .refl W ⊗ᵢₐ tAssoc X Y Z =
    tAssoc (W ⊗ₒ X) Y Z ≫ᵢₐ tAssoc W X (Y ⊗ₒ Z) :=
  IsoA.ext (tPentagon W X Y Z)

theorem tSymmetry_iso (X Y : C) :
    tBraid X Y ≫ᵢₐ tBraid Y X = .refl _ :=
  IsoA.ext (tSymmetry X Y)

theorem tHexagon_iso (X Y Z : C) :
    tAssoc X Y Z ≫ᵢₐ tBraid X (Y ⊗ₒ Z) ≫ᵢₐ tAssoc Y Z X =
    tBraid X Y ⊗ᵢₐ .refl Z ≫ᵢₐ tAssoc Y X Z ≫ᵢₐ .refl Y ⊗ᵢₐ tBraid X Z :=
  IsoA.ext (tHexagon X Y Z)

namespace STFun

variable (F : STFun C D)

theorem mul_inv_nat (f : Mor X X') (g : Mor Y Y') :
    F.map (f ⊗ₐ g) ≫ₐ (F.mul _ _).inv = (F.mul _ _).inv ≫ₐ F.map f ⊗ₐ F.map g :=
  IsoA.inv_natural (F.mul_nat f g)

theorem assoc_iso (X Y Z : C) :
    F.mul X Y ⊗ᵢₐ .refl (F Z) ≫ᵢₐ F.mul _ _ ≫ᵢₐ F.iso (tAssoc X Y Z) =
    tAssoc (F X) (F Y) (F Z) ≫ᵢₐ .refl (F X) ⊗ᵢₐ F.mul Y Z ≫ᵢₐ F.mul _ _ :=
  IsoA.ext (F.assoc X Y Z)

theorem braid_iso (X Y : C) :
    F.mul X Y ≫ᵢₐ F.iso (tBraid X Y) = tBraid _ _ ≫ᵢₐ F.mul Y X :=
  IsoA.ext (F.braid X Y)

end STFun

end

section

variable [Tensor C] [Tensor D]

theorem tLUnit_inv_nat (f : Mor X X') :
    f ≫ₐ (tLUnit _).inv = (tLUnit _).inv ≫ₐ tUnit C ◁ₐ f :=
  IsoA.inv_natural (tLUnit_nat f)

theorem tRUnit_inv_nat (f : Mor X X') :
    f ≫ₐ (tRUnit _).inv = (tRUnit _).inv ≫ₐ f ▷ₐ tUnit C :=
  IsoA.inv_natural (tRUnit_nat f)

theorem tTriangle_iso (X Y : C) :
    tAssoc X (tUnit C) Y ≫ᵢₐ .refl X ⊗ᵢₐ tLUnit Y = tRUnit X ⊗ᵢₐ .refl Y :=
  IsoA.ext (tTriangle X Y)

theorem TFun.lunit_iso (F : TFun C D) (X : C) :
    F.unit ⊗ᵢₐ .refl (F X) ≫ᵢₐ F.mul _ _ ≫ᵢₐ F.iso (tLUnit X) = tLUnit (F X) :=
  IsoA.ext (F.lunit X)

theorem TFun.runit_iso (F : TFun C D) (X : C) :
    .refl (F X) ⊗ᵢₐ F.unit ≫ᵢₐ F.mul _ _ ≫ᵢₐ F.iso (tRUnit X) = tRUnit (F X) :=
  IsoA.ext (F.runit X)

end

end OAI.NumberTheory.Langlands
