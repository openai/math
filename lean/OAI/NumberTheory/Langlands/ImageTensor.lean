module

public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild
public import OAI.NumberTheory.Langlands.AF.Image
public import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Tensor on the full image of a tensor functor

Objects and structural isomorphisms from source category.
Tensor on arrows imported from target, via conjugation by the
given tensor constraints.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.STFun

open scoped Ac

universe u

variable {C D : Ac.{u}} [SemTensor C] [SemTensor D] (F : STFun C D)

variable {X X' Y Y' Z Z' : C}

/-- Tensor two arrows between images. -/
def tm (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) :
    Mor (F (X ⊗ₒ Y)) (F (X' ⊗ₒ Y')) :=
  (F.mul X Y).inv ≫ₐ f ⊗ₐ g ≫ₐ (F.mul X' Y').hom

theorem mul_tm (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) :
    (F.mul X Y).hom ≫ₐ F.tm f g = f ⊗ₐ g ≫ₐ (F.mul X' Y').hom :=
  IsoA.hom_inv_seq ..

theorem tm_map (f : Mor X X') (g : Mor Y Y') :
    F.tm (F.map f) (F.map g) = F.map (f ⊗ₐ g) := by
  rw [tm, F.mul_nat, IsoA.inv_hom_seq]

theorem tm_aid_right (f : Mor X X') (Y : C) :
    F.tm (F.map f) (aid (F Y)) = F.map (f ▷ₐ Y) := by rw [← F.map_aid, F.tm_map]

theorem tm_aid_left (X : C) (g : Mor Y Y') :
    F.tm (aid (F X)) (F.map g) = F.map (X ◁ₐ g) := by rw [← F.map_aid, F.tm_map]

theorem tm_assoc (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) (h : Mor (F Z) (F Z')) :
    F.tm (F.tm f g) h ≫ₐ F.map (tAssoc X' Y' Z').hom =
      F.map (tAssoc X Y Z).hom ≫ₐ F.tm f (F.tm g h) := by
  apply (F.mul _ _).hom_isIso.cancel_left.mp
  have hi : ((F.mul X Y).hom ▷ₐ F Z).IsIso := (tRight _).map_isIso (F.mul X Y).hom_isIso
  apply hi.cancel_left.mp
  rw [raₐ% (F.mul_tm _ _), raₐ% tMap_seq_tMap, Mor.aid_seq, F.mul_tm]
  have ea : ((f ⊗ₐ g) ≫ₐ (F.mul _ _).hom) ⊗ₐ h =
      (f ⊗ₐ g) ⊗ₐ h ≫ₐ (F.mul _ _).hom ▷ₐ F Z' := by rw [tMap_seq_tMap, Mor.seq_aid]
  rw [ea, Mor.seq_assoc, F.assoc, raₐ% tAssoc_nat,
    raₐ% (F.assoc X Y Z), F.mul_tm]
  rw [raₐ% tMap_seq_tMap, raₐ% tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq, F.mul_tm]

theorem tm_braid (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) :
    F.tm f g ≫ₐ F.map (tBraid X' Y').hom = F.map (tBraid X Y).hom ≫ₐ F.tm g f := by
  apply (F.mul _ _).hom_isIso.cancel_left.mp
  rw [raₐ% (F.mul_tm _ _), F.braid, raₐ% (F.braid X Y), F.mul_tm, raₐ% tBraid_nat]

set_option backward.isDefEq.respectTransparency.types false in
@[instance_reducible] def imageSemTensor : SemTensor F.toAF.Image where
  tObj := fun (X Y : C) => (X ⊗ₒ Y : C)
  tMap := F.tm
  tMap_aid X Y := by
    change F.tm (aid (F X)) (aid (F Y)) = aid _
    simp [tm]
  tMap_seq f f' g g' := by
    change F.tm (_ ≫ₐ _) (_ ≫ₐ _) = F.tm _ _ ≫ₐ F.tm _ _
    simp [tm, tMap_seq]
  add_tMap f f' g := by
    change F.tm (_ + _) _ = F.tm _ _ + F.tm _ _
    rw [tm, add_tMap, Mor.add_seq, Mor.seq_add]
    rfl
  tMap_add f g g' := by
    change F.tm _ (_ + _) = F.tm _ _ + F.tm _ _
    rw [tm, tMap_add, Mor.add_seq, Mor.seq_add]
    rfl
  tAssoc := fun (X Y Z : C) => F.toAF.toImage.iso (tAssoc X Y Z)
  tBraid := fun (X Y : C) => F.toAF.toImage.iso (tBraid X Y)
  tAssoc_nat := F.tm_assoc
  tBraid_nat := F.tm_braid
  tPentagon := by
    rintro (W X Y Z : C)
    have h := congrArg F.map (tPentagon W X Y Z)
    simp only [AF.map_seq, ← F.tm_aid_right, ← F.tm_aid_left] at h
    exact h
  tSymmetry := by
    rintro (X Y : C)
    have h := congrArg F.map (tSymmetry X Y)
    rw [AF.map_seq, AF.map_aid] at h
    exact h
  tHexagon := by
    rintro (X Y Z : C)
    have h := congrArg F.map (tHexagon X Y Z)
    simp only [AF.map_seq, ← F.tm_aid_right, ← F.tm_aid_left] at h
    exact h

end OAI.NumberTheory.Langlands.STFun

namespace OAI.NumberTheory.Langlands.TFun

open CategoryTheory.Langlands

open scoped Ac

universe u

variable {C D : Ac.{u}} [Tensor C] [Tensor D] (F : TFun C D)
variable {X X' : C}

theorem tm_runit (f : Mor (F X) (F X')) :
    F.tm f (aid (F (tUnit _))) ≫ₐ F.map (tRUnit X').hom =
      F.map (tRUnit X).hom ≫ₐ f := by
  apply (F.mul _ _).hom_isIso.cancel_left.mp
  have hi : (F X ◁ₐ F.unit.hom).IsIso := (tLeft _).map_isIso F.unit.hom_isIso
  apply hi.cancel_left.mp
  rw [raₐ% (F.mul_tm _ _), raₐ% wl_seq_wr, ← wr_seq_wl,
    Mor.seq_assoc, F.runit, raₐ% (F.runit X), tRUnit_nat]

theorem tm_lunit (f : Mor (F X) (F X')) :
    F.tm (aid (F (tUnit _))) f ≫ₐ F.map (tLUnit X').hom =
      F.map (tLUnit X).hom ≫ₐ f := by
  apply (F.mul _ _).hom_isIso.cancel_left.mp
  have hi : (F.unit.hom ▷ₐ F X).IsIso := (tRight _).map_isIso F.unit.hom_isIso
  apply hi.cancel_left.mp
  rw [raₐ% (F.mul_tm _ _), raₐ% wr_seq_wl, ← wl_seq_wr,
    Mor.seq_assoc, F.lunit, raₐ% (F.lunit X), tLUnit_nat]

@[instance_reducible] def imageTensor : Tensor F.toAF.Image where
  toSemTensor := F.imageSemTensor
  tUnit := tUnit C
  tLUnit := fun (X : C) => F.toAF.toImage.iso (tLUnit X)
  tRUnit := fun (X : C) => F.toAF.toImage.iso (tRUnit X)
  tLUnit_nat := F.tm_lunit
  tRUnit_nat := F.tm_runit
  tTriangle := by
    rintro (X Y : C)
    have h := congrArg F.map (tTriangle X Y)
    rw [AF.map_seq, ← F.tm_aid_left, ← F.tm_aid_right] at h
    exact h

@[instance_reducible] def fromImageT :
    letI := F.imageTensor
    TFun F.toAF.Image D :=
  letI := F.imageTensor
  { toAF := F.toAF.fromImage
    mul := F.mul
    unit := F.unit
    mul_nat := fun f g => (F.mul_tm f g).symm
    assoc := F.assoc
    braid := F.braid
    runit := F.runit
    lunit := F.lunit }

@[instance_reducible] def toImageT :
    letI := F.imageTensor
    TFun C F.toAF.Image :=
  letI := F.imageTensor
  { toAF := F.toAF.toImage
    mul := fun _ _ => IsoA.refl _
    unit := IsoA.refl _
    mul_nat := fun f g => by apply StrictTFun.mul_nat; exact (F.tm_map f g).symm
    assoc := fun _ _ _ => by apply StrictTFun.assoc; rfl
    braid := fun _ _ => by apply StrictTFun.braid; rfl
    runit := fun _ => by apply StrictTFun.runit; rfl
    lunit := fun _ => by apply StrictTFun.lunit; rfl }

end OAI.NumberTheory.Langlands.TFun
