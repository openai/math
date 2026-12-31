module
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-! Conjugating a tensor functor by object-identifications. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.TFun
open scoped Ac

variable {C E : Ac} [Tensor C] [Tensor E]

structure Tie (J : TFun C E) (X : C) (A : E) where
  iso : IsoA A (J X)

namespace Tie

variable {J : TFun C E} {X Y Z X' Y' : C} {A B D A' B' : E}
  (a : Tie J X A) (b : Tie J Y B) (d : Tie J Z D)
  (a' : Tie J X' A') (b' : Tie J Y' B')

def refl (J : TFun C E) (X : C) : Tie J X (J X) :=
  ⟨.refl _⟩

def unit (J : TFun C E) : Tie J (tUnit C) (tUnit E) :=
  ⟨J.unit⟩

def pair : Tie J (X ⊗ₒ Y) (A ⊗ₒ B) :=
  ⟨(a.iso.tensor b.iso).trans (J.mul X Y)⟩

def nor (f : Mor X Y) : Mor A B :=
  a.iso.hom ≫ₐ J.map f ≫ₐ b.iso.inv

theorem nor_eq (f : Mor X Y) (g : Mor A B)
    (h : a.iso.hom ≫ₐ J.map f = g ≫ₐ b.iso.hom) :
    a.nor b f = g := by
  rw [nor, ← Mor.seq_assoc, h]
  simp

theorem nor_aid : a.nor a (aid X) = aid _ := by simp [nor, J.map_aid]

theorem nor_add (f g : Mor X Y) : a.nor b (f+g) = a.nor b f + a.nor b g := by
  simp [nor, J.map_add, Mor.add_seq, Mor.seq_add]

theorem nor_seq (f : Mor X Y) (g : Mor Y Z) :
    a.nor d (f ≫ₐ g) = a.nor b f ≫ₐ b.nor d g := by
  simp [nor, J.map_seq]

theorem nor_slide (f : Mor X Y) :
    a.nor b f ≫ₐ b.iso.hom = a.iso.hom ≫ₐ J.map f := by
  simp [nor]

theorem pair_hom :
    (a.pair b).iso.hom = a.iso.hom ⊗ₐ b.iso.hom ≫ₐ (J.mul X Y).hom := rfl

theorem nor_pair (f : Mor X X') (g : Mor Y Y') :
    (a.pair b).nor (a'.pair b') (f ⊗ₐ g) = a.nor a' f ⊗ₐ b.nor b' g := by
  apply nor_eq
  rw [pair_hom, pair_hom, Mor.seq_assoc, ← J.mul_nat,
    ← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _), ← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _),
    ← tMap_seq, ← tMap_seq, nor_slide, nor_slide]

theorem nor_braid :
    (a.pair b).nor (b.pair a) (tBraid ..).hom = (tBraid ..).hom := by
  apply nor_eq
  rw [pair_hom, pair_hom, Mor.seq_assoc, J.braid, ← Mor.seq_assoc, tBraid_nat, Mor.seq_assoc]

private theorem onLeft {X Y Z : E} (f : Mor X Y) (g : Mor Y Z) (k : Mor A B) :
    (f ≫ₐ g) ⊗ₐ k = f ⊗ₐ k ≫ₐ g ▷ₐ B := by
  simpa using tMap_seq f g k (aid B)

private theorem onRight {X Y Z : E} (k : Mor A B) (f : Mor X Y) (g : Mor Y Z) :
    k ⊗ₐ (f ≫ₐ g) = k ⊗ₐ f ≫ₐ B ◁ₐ g := by
  simpa using tMap_seq k (aid B) f g

theorem nor_assoc :
    ((a.pair b).pair d).nor (a.pair (b.pair d)) (tAssoc ..).hom = (tAssoc ..).hom := by
  apply nor_eq
  rw [pair_hom, pair_hom, pair_hom, pair_hom, onLeft, onRight]
  simp only [Mor.seq_assoc]
  rw [J.assoc X Y Z, ← Mor.seq_assoc, tAssoc_nat, Mor.seq_assoc]

theorem nor_lunit :
    ((unit J).pair a).nor a (tLUnit _).hom = (tLUnit _).hom := by
  apply nor_eq
  have e : (unit J).iso.hom = aid _ ≫ₐ (J.unit).hom := by
    rw [Mor.aid_seq]; rfl
  rw [pair_hom, e, onLeft]
  simp only [Mor.seq_assoc]
  rw [J.lunit, tLUnit_nat]

theorem nor_runit :
    (a.pair (unit J)).nor a (tRUnit _).hom = (tRUnit _).hom := by
  apply nor_eq
  have e : (unit J).iso.hom = aid _ ≫ₐ (J.unit).hom := by
    rw [Mor.aid_seq]; rfl
  rw [pair_hom, e, onRight]
  simp only [Mor.seq_assoc]
  rw [J.runit, tRUnit_nat]

end Tie

end OAI.NumberTheory.Langlands.TFun
