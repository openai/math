module

public import OAI.NumberTheory.Langlands.ImageTensor
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Passage on full image categories

A square of additive functors commuting up to natural iso restricts on full
images. If tensor-compatible the functor on images is a tensor functor with
prescribed multiplication and unit.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open scoped Ac

universe u

variable {A B C D : Ac.{u}}

namespace AI
variable {F : AF A C} {G : AF B D} {P : AF A B} {Q : AF C D}
variable (e : AI (F.seq Q) (P.seq G))

def corner (X : A) : IsoA (Q (F X)) (G (P X)) := e.app X

def turn {X Y : A} (f : Mor (F X) (F Y)) : Mor (G (P X)) (G (P Y)) :=
  (e.corner X).inv ≫ₐ Q.map f ≫ₐ (e.corner Y).hom

theorem corner_turn {X Y : A} (f : Mor (F X) (F Y)) :
    (e.corner X).hom ≫ₐ e.turn f = Q.map f ≫ₐ (e.corner Y).hom := by simp [turn]

theorem turn_map {X Y : A} (f : Mor X Y) : e.turn (F.map f) = G.map (P.map f) :=
  (e.corner _).hom_isIso.cancel_left.mp ((e.corner_turn _).trans (e.natural f))

@[instance_reducible] def imageF : AF F.Image G.Image where
  obj X := P X
  map f := e.turn f
  map_aid := by
    rintro (X : A)
    change e.turn (aid (F X)) = aid _
    simp [turn]
  map_seq := by
    rintro (X Y Z : A) (f : Mor (F X) (F Y)) (g : Mor (F Y) (F Z))
    change e.turn (f ≫ₐ g) = e.turn f ≫ₐ e.turn g
    simp [turn]
  map_add := by
    rintro (X Y : A) (f g : Mor (F X) (F Y))
    change e.turn (f + g) = e.turn f + e.turn g
    simp [turn,Mor.add_seq,Mor.seq_add]

theorem imageF_map {X Y : A} (f : Mor X Y) :
    e.imageF.map (F.toImage.map f) = G.toImage.map (P.map f) :=
  e.turn_map f

def imageAI : AI (F.fromImage.seq Q) (e.imageF.seq G.fromImage) where
  app X := e.corner X
  natural f := (e.corner_turn f).symm

end AI

namespace TI
variable [Tensor A] [Tensor B] [Tensor C] [Tensor D]
variable {F : TFun A C} {G : TFun B D} {P : TFun A B} {Q : TFun C D}
variable (e : TI (F.seq Q) (P.seq G))

-- inference of e.toAI.turn needs annotation AF.
abbrev square : AI (F.toAF.seq Q.toAF) (P.toAF.seq G.toAF) := e.toAI

theorem square_mul (X Y : A) :
    (Q.mul (F X) (F Y)).hom ≫ₐ Q.map (F.mul X Y).hom ≫ₐ
        (e.square.corner (X ⊗ₒ Y)).hom =
      (e.square.corner X).hom ⊗ₐ (e.square.corner Y).hom ≫ₐ
        (G.mul (P X) (P Y)).hom ≫ₐ G.map (P.mul X Y).hom := by
  rw [← Mor.seq_assoc]
  exact e.mul X Y

theorem turn_tensor {X X' Y Y' : A} (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) :
    G.tm (e.square.turn f) (e.square.turn g) ≫ₐ G.map (P.mul X' Y').hom =
      G.map (P.mul X Y).hom ≫ₐ e.square.turn (F.tm f g) := by
  apply (G.mul _ _).hom_isIso.cancel_left.mp
  have hi : ((e.square.corner X).hom ⊗ₐ (e.square.corner Y).hom).IsIso :=
    ((e.square.corner X).tensor (e.square.corner Y)).hom_isIso
  apply hi.cancel_left.mp
  rw [← raₐ% (e.square_mul X Y),e.square.corner_turn,
    ← raₐ% (Q.toAF.map_seq _ _),F.mul_tm,
    raₐ% (Q.toAF.map_seq _ _), ← raₐ% (Q.mul_nat f g),
    e.square_mul X' Y',
    raₐ% (G.mul_tm _ _), raₐ% tMap_seq_tMap, raₐ% tMap_seq_tMap,
    e.square.corner_turn,e.square.corner_turn]

@[instance_reducible] def imageT :
    letI := F.imageTensor
    letI := G.imageTensor
    TFun F.toAF.Image G.toAF.Image :=
  letI := F.imageTensor
  letI := G.imageTensor
  { toAF := e.square.imageF
    mul := fun X Y ↦ G.toAF.toImage.iso (P.mul X Y)
    unit := G.toAF.toImage.iso P.unit
    mul_nat := fun f g ↦ e.turn_tensor f g
    assoc := by
      rintro (X Y Z : A)
      have h := congrArg G.map (P.assoc X Y Z)
      simp only [AF.map_seq] at h
      rw [← G.tm_aid_right, ← G.tm_aid_left,
        ← e.square.turn_map (tAssoc X Y Z).hom] at h
      exact h
    braid := by
      rintro (X Y : A)
      have h := congrArg G.map (P.braid X Y)
      simp only [AF.map_seq] at h
      rw [← e.square.turn_map (tBraid X Y).hom] at h
      exact h
    lunit := by
      rintro (X : A)
      have h := congrArg G.map (P.lunit X)
      simp only [AF.map_seq] at h
      rw [← G.tm_aid_right, ← e.square.turn_map (tLUnit X).hom] at h
      exact h
    runit := by
      rintro (X : A)
      have h := congrArg G.map (P.runit X)
      simp only [AF.map_seq] at h
      rw [← G.tm_aid_left, ← e.square.turn_map (tRUnit X).hom] at h
      exact h }

def imageTI :
    letI := F.imageTensor
    letI := G.imageTensor
    TI (F.fromImageT.seq Q) (e.imageT.seq G.fromImageT) :=
  letI := F.imageTensor
  letI := G.imageTensor
  { toAI := e.square.imageAI, mul := e.mul, unit := e.unit }

end TI

/-- The multiplication law between tensor functors implies the unit
law, for a natural iso. -/
def TI.ofMul {A B : Ac} [Tensor A] [Tensor B] {F G : TFun A B}
    (e : AI F.toAF G.toAF)
    (m : ∀ X Y, (F.mul X Y).hom ≫ₐ (e.app (X ⊗ₒ Y)).hom =
      (e.app X).hom ⊗ₐ (e.app Y).hom ≫ₐ (G.mul X Y).hom) :
    TI F G where
  toAI := e
  mul := m
  unit := by
    have h (X : A) :
        (e.app X).hom ⊗ₐ (F.unit.hom ≫ₐ (e.app (tUnit A)).hom) =
        (e.app X).hom ⊗ₐ G.unit.hom := by
      apply (G.mul X _).hom_isIso.cancel_right.mp
      apply (G.toAF.map_isIso (tRUnit X).hom_isIso).cancel_right.mp
      calc
        _ = F X ◁ₐ F.unit.hom ≫ₐ ((e.app X).hom ⊗ₐ (e.app _).hom ≫ₐ
              (G.mul X _).hom) ≫ₐ G.map (tRUnit X).hom := by
                simp only [Mor.seq_assoc]
                rw [raₐ% tMap_seq_tMap,Mor.aid_seq]
        _ = (tRUnit _).hom ≫ₐ (e.app X).hom := by
          rw [← m,Mor.seq_assoc, ← e.natural, raₐ% (F.runit X)]
        _ = (e.app X).hom ▷ₐ tUnit B ≫ₐ (tRUnit _).hom := by rw [tRUnit_nat]
        _ = _ := by rw [← G.runit, raₐ% tMap_seq_tMap]; simp
    have eq := congrArg (fun f ↦ F.unit.hom ▷ₐ tUnit B ≫ₐ f ≫ₐ
      ((F.unit.trans (e.app _)).inv ▷ₐ G (tUnit A)) ≫ₐ (tLUnit _).hom)
      (h (tUnit A))
    simp only [raₐ% tMap_seq_tMap,IsoA.trans_inv] at eq
    simp only [IsoA.hom_inv_seq,IsoA.hom_inv,Mor.aid_seq,
      Mor.seq_aid,tLUnit_nat] at eq
    exact (tLUnit _).hom_isIso.cancel_left.mp eq

end OAI.NumberTheory.Langlands
