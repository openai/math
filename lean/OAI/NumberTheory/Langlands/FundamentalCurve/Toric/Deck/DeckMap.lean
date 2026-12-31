module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mixer
public import OAI.CategoryTheory.Langlands.SwapRight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowMixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Whiskering on windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

namespace Deck

open CategoryTheory.Langlands

variable {R : Arith} (v : R.Place) {X X' X'' Y Y' Y'' : R.C}

def right (f : Mor (deck v X) (deck v X')) (g : Mor Y Y') :
    Mor (deck v (X ⊗ₒ Y)) (deck v (X' ⊗ₒ Y')) :=
  (tSwapRight X (v.window (-1) 1) Y).inv ≫ₐ
    f ⊗ₐ g ≫ₐ (tSwapRight X' (v.window (-1) 1) Y').hom

lemma right_seq (f : Mor (deck v X) (deck v X')) (f' : Mor (deck v X') (deck v X''))
    (g : Mor Y Y') (g' : Mor Y' Y'') :
    right v (f ≫ₐ f') (g ≫ₐ g') = right v f g ≫ₐ right v f' g' := by
  simp [right, tMap_seq]

lemma right_map (f : Mor X X') (g : Mor Y Y') :
    right v ((deck v).map f) g = (deck v).map (f ⊗ₐ g) := by
  unfold right
  rw [show (deck v).map f = f ⊗ₐ aid _ from rfl, tSwapRight_nat, ← Mor.seq_assoc,
    IsoA.inv_hom, Mor.aid_seq]
  rfl

lemma right_aid : right v (aid (deck v X)) (aid Y) = aid _ := by
  rw [← (deck v).map_aid X, right_map, tMap_aid, AF.map_aid]

lemma right_zero (g : Mor Y Y') :
    right v (0 : Mor (deck v X) (deck v X')) g = 0 := by
  simp [right]

lemma right_cylinder (A A' B : R.Bundle)
    (f : Mor (deck v A.obj) (deck v A'.obj)) (U : Sb (deck v B.obj)) :
    (right v f (aid B.obj)).push (v.rgt (-1) 1 A B U) ≤ v.rgt (-1) 1 A' B U := by
  obtain ⟨W,rfl⟩ := v.reduce_image (-1) 1 U
  rw [Place.via_rgt_image, Place.via_rgt_image, right, ← Mor.seq_push,
    ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq, Mor.seq_push, Sb.push_tensor, Mor.aid_push]
  exact Mor.push_mono _ (Sb.tensor_mono le_top le_rfl)

def left (f : Mor X X') (g : Mor (deck v Y) (deck v Y')) :
    Mor (deck v (X ⊗ₒ Y)) (deck v (X' ⊗ₒ Y')) :=
  (tAssoc X Y (v.window (-1) 1)).hom ≫ₐ
    f ⊗ₐ g ≫ₐ (tAssoc X' Y' (v.window (-1) 1)).inv

lemma left_seq (f : Mor X X') (f' : Mor X' X'')
    (g : Mor (deck v Y) (deck v Y')) (g' : Mor (deck v Y') (deck v Y'')) :
    left v (f ≫ₐ f') (g ≫ₐ g') = left v f g ≫ₐ left v f' g' := by
  simp [left, tMap_seq]

lemma left_map (f : Mor X X') (g : Mor Y Y') :
    left v f ((deck v).map g) = (deck v).map (f ⊗ₐ g) := by
  unfold left
  rw [show (deck v).map g = g ⊗ₐ aid _ from rfl, ← Mor.seq_assoc,
    ← tAssoc_nat, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  rfl

lemma left_aid : left v (aid X) (aid (deck v Y)) = aid _ := by
  rw [← (deck v).map_aid Y, left_map, tMap_aid, AF.map_aid]

lemma left_zero (f : Mor X X') :
    left v f (0 : Mor (deck v Y) (deck v Y')) = 0 := by
  simp [left]

end Deck
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
