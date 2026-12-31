module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Notation for a second product (local window categories)

`X ⋆ₒ Y` and `f ⋆ₐ g` are just `tObj`, `tMap` using `StarTensor.alt` instead
of the canonical `SemTensor`. To work in isolation with the star product
(e.g. using tensor coherence API), use `letI : SemTensor C := StarTensor.alt`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- Alternative symmetric semimonoidal structure on an additive category.
Not exposed to instance search as `SemTensor`; can coexist with a `SemTensor`. -/
class StarTensor (C : Ac) where
  alt : SemTensor C

variable {C : Ac} [StarTensor C]

abbrev sObj (X Y : C) : C := @tObj C StarTensor.alt X Y

abbrev sMap {X X' Y Y' : C} (f : Mor X X') (g : Mor Y Y') :
    Mor (sObj X Y) (sObj X' Y') := @tMap C StarTensor.alt _ _ _ _ f g

namespace Ac

scoped infixr:85 " ⋆ₒ " => sObj
scoped infixr:85 " ⋆ₐ " => sMap
scoped notation:86 X:87 " ◁ₛ " g:86 => sMap (OAI.NumberTheory.Langlands.aid X) g
scoped notation:86 f:86 " ▷ₛ " Y:87 => sMap f (OAI.NumberTheory.Langlands.aid Y)

end Ac

open scoped Ac

abbrev sAssoc (X Y Z : C) : IsoA ((X ⋆ₒ Y) ⋆ₒ Z) (X ⋆ₒ Y ⋆ₒ Z) :=
  @tAssoc C StarTensor.alt X Y Z

abbrev sBraid (X Y : C) : IsoA (X ⋆ₒ Y) (Y ⋆ₒ X) :=
  @tBraid C StarTensor.alt X Y

abbrev sLeft (X : C) : AF C C := @tLeft C StarTensor.alt X

abbrev sRight (Y : C) : AF C C := @tRight C StarTensor.alt Y

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [StarTensor C] {X X' X'' Y Y' Y'' Z Z' : C}

@[simp] theorem sMap_aid (X Y : C) : aid X ⋆ₐ aid Y = aid (X ⋆ₒ Y) := by
  let : SemTensor C := StarTensor.alt
  exact tMap_aid X Y

theorem sMap_seq (f : Mor X X') (f' : Mor X' X'') (g : Mor Y Y') (g' : Mor Y' Y'') :
    (f ≫ₐ f') ⋆ₐ (g ≫ₐ g') = f ⋆ₐ g ≫ₐ f' ⋆ₐ g' := by
  let : SemTensor C := StarTensor.alt
  exact tMap_seq f f' g g'

theorem add_sMap (f f' : Mor X X') (g : Mor Y Y') :
    (f + f') ⋆ₐ g = f ⋆ₐ g + f' ⋆ₐ g := by
  let : SemTensor C := StarTensor.alt
  exact add_tMap f f' g

theorem sMap_add (f : Mor X X') (g g' : Mor Y Y') :
    f ⋆ₐ (g + g') = f ⋆ₐ g + f ⋆ₐ g' := by
  let : SemTensor C := StarTensor.alt
  exact tMap_add f g g'

theorem sAssoc_nat (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    (f ⋆ₐ g) ⋆ₐ h ≫ₐ (sAssoc _ _ _).hom = (sAssoc _ _ _).hom ≫ₐ f ⋆ₐ g ⋆ₐ h := by
  let : SemTensor C := StarTensor.alt
  exact tAssoc_nat f g h

theorem sBraid_nat (f : Mor X X') (g : Mor Y Y') :
    f ⋆ₐ g ≫ₐ (sBraid _ _).hom = (sBraid _ _).hom ≫ₐ g ⋆ₐ f := by
  let : SemTensor C := StarTensor.alt
  exact tBraid_nat f g

@[simp] theorem sSymmetry (X Y : C) : (sBraid X Y).hom ≫ₐ (sBraid Y X).hom = aid _ := by
  let : SemTensor C := StarTensor.alt
  exact tSymmetry X Y

theorem sMap_seq_sMap (f : Mor X X') (g : Mor Y Y') (f' : Mor X' X'') (g' : Mor Y' Y'') :
    f ⋆ₐ g ≫ₐ f' ⋆ₐ g' = (f ≫ₐ f') ⋆ₐ (g ≫ₐ g') :=
  (sMap_seq _ _ _ _).symm

theorem swl_seq (X : C) (g : Mor Y Y') (g' : Mor Y' Y'') :
    X ◁ₛ (g ≫ₐ g') = X ◁ₛ g ≫ₐ X ◁ₛ g' := by
  rw [sMap_seq_sMap, Mor.aid_seq]

theorem swr_seq (f : Mor X X') (f' : Mor X' X'') (Y : C) :
    (f ≫ₐ f') ▷ₛ Y = f ▷ₛ Y ≫ₐ f' ▷ₛ Y := by
  rw [sMap_seq_sMap, Mor.aid_seq]

theorem swl_seq_swr (f : Mor X X') (g : Mor Y Y') : X ◁ₛ g ≫ₐ f ▷ₛ Y' = f ⋆ₐ g := by
  rw [sMap_seq_sMap, Mor.aid_seq, Mor.seq_aid]

theorem swr_seq_swl (f : Mor X X') (g : Mor Y Y') : f ▷ₛ Y ≫ₐ X' ◁ₛ g = f ⋆ₐ g := by
  rw [sMap_seq_sMap, Mor.aid_seq, Mor.seq_aid]

end OAI.NumberTheory.Langlands
