module

public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild
public import OAI.NumberTheory.Langlands.AF.Image
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Factoring a tensor functor through its full image

`F.Expansion` adds to the source all arrows between images. It inherits
the tensor structure by conjugation from the target; `F.expand` into this
category is tensor-strict, the second factor `F.contract` fully faithful.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TFun

open CategoryTheory.Langlands

open scoped Ac

universe u

variable {C D : Ac.{u}} [Tensor C] [Tensor D] (F : TFun C D)

namespace ExpansionAux

variable {X X' X'' Y Y' Y'' Z Z' : C}

def tm (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) :
    Mor (F (X ⊗ₒ Y)) (F (X' ⊗ₒ Y')) :=
  (F.mul _ _).inv ≫ₐ f ⊗ₐ g ≫ₐ (F.mul _ _).hom

variable (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) (h : Mor (F Z) (F Z'))

theorem tm_sq : (F.mul X Y).hom ≫ₐ tm F f g = f ⊗ₐ g ≫ₐ (F.mul X' Y').hom := by
  simp [tm]

theorem tm_map (f : Mor X X') (g : Mor Y Y') :
    tm F (F.map f) (F.map g) = F.map (f ⊗ₐ g) := by
  rw [tm,F.mul_nat,IsoA.inv_hom_seq]

theorem tm_comp (f' : Mor (F X') (F X'')) (g' : Mor (F Y') (F Y'')) :
    tm F (f ≫ₐ f') (g ≫ₐ g') = tm F f g ≫ₐ tm F f' g' := by
  simp [tm,tMap_seq,Mor.seq_assoc]

theorem tm_id (X Y : C) :
    tm F (aid (F X)) (aid (F Y)) = aid _ := by simp [tm,tMap_aid]

theorem tm_al (f' : Mor (F X) (F X')) :
    tm F (f+f') g = tm F f g + tm F f' g := by rw [tm, add_tMap, Mor.add_seq, Mor.seq_add]; rfl

theorem tm_ar (g' : Mor (F Y) (F Y')) :
    tm F f (g+g') = tm F f g + tm F f g' := by rw [tm, tMap_add, Mor.add_seq, Mor.seq_add]; rfl

theorem tm_braid :
    tm F f g ≫ₐ F.map (tBraid X' Y').hom = F.map (tBraid X Y).hom ≫ₐ tm F g f := by
  apply (F.mul X Y).hom_isIso.cancel_left.mp
  rw [raₐ% tm_sq, raₐ% F.braid,F.braid,tm_sq,raₐ% tBraid_nat]

theorem tm_assoc :
    tm F (tm F f g) h ≫ₐ F.map (tAssoc X' Y' Z').hom =
      F.map (tAssoc X Y Z).hom ≫ₐ tm F f (tm F g h) := by
  apply (F.mul (X ⊗ₒ Y) Z).hom_isIso.cancel_left.mp
  have i : ((F.mul X Y).hom ▷ₐ F Z).IsIso :=
    ((F.mul X Y).tensor (.refl _)).hom_isIso
  apply i.cancel_left.mp
  rw [raₐ% F.assoc, raₐ% tm_sq, tm_sq]
  rw [← raₐ% tMap_seq,tm_sq,Mor.aid_seq, ← raₐ% tMap_seq, tm_sq,Mor.aid_seq]
  conv => lhs; rw [← Mor.seq_aid h, tMap_seq,Mor.seq_assoc,F.assoc]
  rw [raₐ% tAssoc_nat, ← raₐ% tMap_seq,Mor.seq_aid]

theorem tm_lunit :
    tm F (aid (F (tUnit C))) f ≫ₐ F.map (tLUnit X').hom = F.map (tLUnit X).hom ≫ₐ f := by
  apply (F.mul (tUnit C) X).hom_isIso.cancel_left.mp
  have i : (F.unit.hom ▷ₐ F X).IsIso := (F.unit.tensor (.refl _)).hom_isIso
  apply i.cancel_left.mp
  rw [raₐ% F.lunit, raₐ% tm_sq, ← raₐ% tMap_seq,Mor.aid_seq,Mor.seq_aid]
  rw [← Mor.aid_seq F.unit.hom]
  conv => lhs; rw [← Mor.seq_aid f,tMap_seq,Mor.seq_assoc,F.lunit,tLUnit_nat]

theorem tm_runit :
    tm F f (aid (F (tUnit C))) ≫ₐ F.map (tRUnit X').hom = F.map (tRUnit X).hom ≫ₐ f := by
  apply (F.mul X (tUnit C)).hom_isIso.cancel_left.mp
  have i : (F X ◁ₐ F.unit.hom).IsIso := ((IsoA.refl _).tensor F.unit).hom_isIso
  apply i.cancel_left.mp
  rw [raₐ% F.runit, raₐ% tm_sq, ← raₐ% tMap_seq,Mor.aid_seq,Mor.seq_aid]
  rw [← Mor.aid_seq F.unit.hom]
  conv => lhs; rw [← Mor.seq_aid f,tMap_seq,Mor.seq_assoc,F.runit,tRUnit_nat]

theorem pent (W X Y Z : C) :
    tm F (F.map (tAssoc W X Y).hom) (aid (F Z)) ≫ₐ
      F.map (tAssoc _ _ _).hom ≫ₐ tm F (aid (F W)) (F.map (tAssoc X Y Z).hom) =
      F.map (tAssoc (W ⊗ₒ X) Y Z).hom ≫ₐ F.map (tAssoc W X _).hom := by
  rw [← F.map_aid, ← F.map_aid W, tm_map,tm_map, ← F.map_seq, ← F.map_seq,
    tPentagon,F.toAF.map_seq]

theorem sym (X Y : C) :
    F.map (tBraid X Y).hom ≫ₐ F.map (tBraid Y X).hom = aid _ := by
  rw [← F.map_seq,tSymmetry,F.map_aid]

theorem hex (X Y Z : C) :
    F.map (tAssoc X Y Z).hom ≫ₐ F.map (tBraid _ _).hom ≫ₐ F.map (tAssoc Y Z X).hom =
      tm F (F.map (tBraid X Y).hom) (aid (F Z)) ≫ₐ F.map (tAssoc Y X Z).hom ≫ₐ
        tm F (aid (F Y)) (F.map (tBraid X Z).hom) := by
  rw [← F.map_aid, ← F.map_aid Y, tm_map,tm_map, ← F.map_seq, ← F.map_seq,
    tHexagon, F.map_seq,F.map_seq]

theorem triangle (X Y : C) :
    F.map (tAssoc X (tUnit C) Y).hom ≫ₐ tm F (aid (F X)) (F.map (tLUnit Y).hom) =
      tm F (F.map (tRUnit X).hom) (aid (F Y)) := by
  rw [← F.map_aid, ← F.map_aid Y, tm_map,tm_map, ← F.map_seq,tTriangle]

end ExpansionAux

def Expansion : Ac := F.toAF.Image

@[instance_reducible] def origins (X : F.Expansion) : C := X

@[instance_reducible] def expansionIn : AF C F.Expansion := F.toAF.toImage

@[instance_reducible] def expansionOut : AF F.Expansion D := F.toAF.fromImage

open ExpansionAux

instance : Tensor F.Expansion where
  tUnit := F.expansionIn (tUnit C)
  tObj X Y := F.expansionIn (F.origins X ⊗ₒ F.origins Y)
  tMap {X X' Y Y'} := @tm _ _ _ _ F (F.origins X) (F.origins X') (F.origins Y) (F.origins Y')
  tMap_aid X Y := tm_id F (F.origins X) (F.origins Y)
  tMap_seq f f' g g' := tm_comp F f g f' g'
  add_tMap f f' g := tm_al F f g f'
  tMap_add f g g' := tm_ar F f g g'
  tAssoc X Y Z := F.expansionIn.iso (tAssoc (F.origins X) (F.origins Y) (F.origins Z))
  tBraid _ _ := F.expansionIn.iso (tBraid _ _)
  tLUnit _ := F.expansionIn.iso (tLUnit _)
  tRUnit _ := F.expansionIn.iso (tRUnit _)
  tAssoc_nat f g h := tm_assoc F f g h
  tBraid_nat f g := tm_braid F f g
  tLUnit_nat f := tm_lunit F f
  tRUnit_nat f := tm_runit F f
  tPentagon w x y z := pent F w x y z
  tHexagon x y z := hex F x y z
  tSymmetry x y := sym F x y
  tTriangle x y := triangle F x y

@[instance_reducible]
def expand : TFun C F.Expansion where
  toAF := F.expansionIn
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := by apply StrictTFun.mul_nat; exact (tm_map F f g).symm
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

@[instance_reducible]
def contract : TFun F.Expansion D where
  toAF := F.expansionOut
  mul X Y := F.mul (F.origins X) (F.origins Y)
  unit := F.unit
  mul_nat f g := (tm_sq F f g).symm
  assoc X Y Z := F.assoc X Y Z
  braid X Y := F.braid X Y
  lunit X := F.lunit X
  runit X := F.runit X

theorem expand_bijective : Function.Bijective F.expand.toAF.obj :=
  ⟨fun _ _ h => h, fun X => ⟨F.origins X,rfl⟩⟩

theorem contract_full : F.contract.toAF.Full := F.toAF.fromImage_full

theorem contract_faithful : F.contract.toAF.Faithful := F.toAF.fromImage_faithful

theorem contract_expand (X : C) : F.contract (F.expand X) = F X := rfl

theorem contract_expand_map {X Y : C} (f : Mor X Y) :
    F.contract.map (F.expand.map f) = F.map f := rfl

theorem expand_seq_contract : F.expand.seq F.contract = F := by
  refine TFun.hext (fun _ => rfl) (fun _ => HEq.rfl) ?_ ?_
  · intro X Y
    apply heq_of_eq
    apply IsoA.ext
    exact Mor.seq_aid (F.mul X Y).hom
  · apply heq_of_eq
    apply IsoA.ext
    exact Mor.seq_aid F.unit.hom

end OAI.NumberTheory.Langlands.TFun
