module
public import OAI.NumberTheory.Langlands.Ribbon.Rail

/-! Normalization by Ribbon, rebracketed. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Ribbon
open scoped Ac

variable {C : Ac} [Tensor C]

/-- An identification of a proposed normalized stack `A`. -/
structure Tie (J : Ribbon C) (X : C) (e : ℝ) (A : C) where
  iso : IsoA A (J.hold X e)

namespace Tie

variable {J : Ribbon C} {X Y Z X' Y' A B D A' B' : C} {x y z x' y' : ℝ}
  (a : Tie J X x A) (b : Tie J Y y B) (d : Tie J Z z D)
  (a' : Tie J X' x' A') (b' : Tie J Y' y' B')

def refl (J : Ribbon C) (X : C) (x : ℝ) : Tie J X x (J.hold X x) :=
  ⟨.refl _⟩

def unit (J : Ribbon C) : Tie J (tUnit C) 0 (tUnit C) :=
  ⟨J.holdUnit _ rfl⟩

def pair : Tie J (X ⊗ₒ Y) (x+y) (A ⊗ₒ B) :=
  ⟨(a.iso.tensor b.iso).trans (J.holdMul X x Y y _ rfl)⟩

def nor (f : Mor X Y) : Mor A B :=
  a.iso.hom ≫ₐ J.holdMap f x y ≫ₐ b.iso.inv

theorem nor_eq (f : Mor X Y) (g : Mor A B)
    (h : a.iso.hom ≫ₐ J.holdMap f x y = g ≫ₐ b.iso.hom) :
    a.nor b f = g := by
  rw [nor, ← Mor.seq_assoc, h]
  simp

theorem nor_aid : a.nor a (aid X) = aid _ := by simp [nor, J.holdMap_id]

theorem nor_add (f g : Mor X Y) : a.nor b (f+g) = a.nor b f + a.nor b g := by
  simp [nor, J.holdMap_add, Mor.add_seq, Mor.seq_add]

theorem nor_seq (h : x = y ∨ y = z) (f : Mor X Y) (g : Mor Y Z) :
    a.nor d (f ≫ₐ g) = a.nor b f ≫ₐ b.nor d g := by
  simp [nor, J.holdMap_seq h]

theorem nor_slide (f : Mor X Y) :
    a.nor b f ≫ₐ b.iso.hom = a.iso.hom ≫ₐ J.holdMap f x y := by
  simp [nor]

theorem pair_hom :
    (a.pair b).iso.hom = a.iso.hom ⊗ₐ b.iso.hom ≫ₐ (J.holdMul X x Y y _ rfl).hom := rfl

theorem nor_pair (h : x = x' ∨ y = y') (f : Mor X X') (g : Mor Y Y') :
    (a.pair b).nor (a'.pair b') (f ⊗ₐ g) = a.nor a' f ⊗ₐ b.nor b' g := by
  apply nor_eq
  rw [pair_hom, pair_hom, Mor.seq_assoc, ← J.holdMul_nat f g rfl rfl h,
    ← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _), ← Mor.seq_assoc (_ ⊗ₐ _) (_ ⊗ₐ _),
    ← tMap_seq, ← tMap_seq, nor_slide, nor_slide]

theorem nor_braid :
    (a.pair b).nor (b.pair a) (tBraid ..).hom = (tBraid ..).hom := by
  apply nor_eq
  rw [pair_hom, pair_hom, Mor.seq_assoc, J.hold_braid, ← Mor.seq_assoc, tBraid_nat, Mor.seq_assoc]

private theorem onLeft (f : Mor X Y) (g : Mor Y Z) (k : Mor A B) :
    (f ≫ₐ g) ⊗ₐ k = f ⊗ₐ k ≫ₐ g ▷ₐ B := by
  simpa using tMap_seq f g k (aid B)

private theorem onRight (k : Mor A B) (f : Mor X Y) (g : Mor Y Z) :
    k ⊗ₐ (f ≫ₐ g) = k ⊗ₐ f ≫ₐ B ◁ₐ g := by
  simpa using tMap_seq k (aid B) f g

theorem nor_assoc :
    ((a.pair b).pair d).nor (a.pair (b.pair d)) (tAssoc ..).hom = (tAssoc ..).hom := by
  apply nor_eq
  rw [pair_hom, pair_hom, pair_hom, pair_hom, onLeft, onRight]
  simp only [Mor.seq_assoc]
  rw [J.hold_assoc X Y Z rfl rfl rfl rfl, ← Mor.seq_assoc, tAssoc_nat, Mor.seq_assoc]

theorem nor_lunit :
    ((unit J).pair a).nor a (tLUnit _).hom = (tLUnit _).hom := by
  apply nor_eq
  have e : (unit J).iso.hom = aid _ ≫ₐ (J.holdUnit 0 rfl).hom := by
    rw [Mor.aid_seq]; rfl
  rw [pair_hom, e, onLeft]
  simp only [Mor.seq_assoc]
  rw [J.hold_lunit, tLUnit_nat]

theorem nor_runit :
    (a.pair (unit J)).nor a (tRUnit _).hom = (tRUnit _).hom := by
  apply nor_eq
  have e : (unit J).iso.hom = aid _ ≫ₐ (J.holdUnit 0 rfl).hom := by
    rw [Mor.aid_seq]; rfl
  rw [pair_hom, e, onRight]
  simp only [Mor.seq_assoc]
  rw [J.hold_runit, tRUnit_nat]

theorem nor_scalar (f : Mor (tUnit C) (tUnit C)) :
    (unit J).nor (unit J) f = f :=
  nor_eq _ _ f f (J.hold_scalar f rfl)

end Tie

end OAI.NumberTheory.Langlands.Ribbon
