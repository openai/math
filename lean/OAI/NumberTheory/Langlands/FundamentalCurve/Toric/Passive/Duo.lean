module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Passive
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Generic cabling for padding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac

namespace Passive

open CategoryTheory.Langlands

variable {C : Ac} [Abel C] [Tensor C]
variable (P : C) {X Y Z : C}

/-- Interleave three axes with pads. -/
def three (X Y Z : C) :
    IsoA ((P ⊗ₒ (P ⊗ₒ P)) ⊗ₒ (X ⊗ₒ (Y ⊗ₒ Z)))
      ((P ⊗ₒ X) ⊗ₒ ((P ⊗ₒ Y) ⊗ₒ (P ⊗ₒ Z))) :=
  (tInterchange ..).trans ((IsoA.refl _).tensor (tInterchange ..))

def trio (U : Sb (X ⊗ₒ (Y ⊗ₒ Z))) :
    Sb ((P ⊗ₒ X) ⊗ₒ ((P ⊗ₒ Y) ⊗ₒ (P ⊗ₒ Z))) :=
  (three P X Y Z).hom.push (.tensor ⊤ U)

omit [Abel C] in
private lemma assoc_three :
    (tAssoc P P P).hom ⊗ₐ (tAssoc X Y Z).hom ≫ₐ (three P X Y Z).hom =
      (tInterchange ..).hom ≫ₐ (tInterchange ..).hom ⊗ₐ aid _ ≫ₐ (tAssoc ..).hom := by
  unfold three tInterchange
  strings

private def flip (X Y Z : C) : IsoA (X ⊗ₒ (Y ⊗ₒ Z)) (X ⊗ₒ (Z ⊗ₒ Y)) :=
  (IsoA.refl _).tensor (tBraid ..)

omit [Abel C] in
private lemma flip_three :
    (flip P P P).hom ⊗ₐ (flip X Y Z).hom ≫ₐ (three P X Z Y).hom =
      (three P X Y Z).hom ≫ₐ (flip ..).hom := by
  unfold three flip tInterchange
  strings

variable [TensorRightExact C]

private lemma shuffle {W : C} (w : Sb W) (x : Sb X) (y : Sb Y) (z : Sb Z) :
    (tInterchange W X Y Z).hom.push ((w.tensor x).tensor (y.tensor z)) =
      (w.tensor y).tensor (x.tensor z) := by
  rw [← w.range_incl, ← x.range_incl, ← y.range_incl, ← z.range_incl]
  simp only [← Mor.range_tensor, ← Mor.range_seq, tInterchange_nat]
  exact (tInterchange ..).hom_epic.range_seq _

lemma duo_tensor (x : Sb X) (y : Sb Y) :
    duo P (x.tensor y) = (.tensor ⊤ x : Sb (P ⊗ₒ X)).tensor (.tensor ⊤ y) := by
  simpa only [duo, Sb.top_tensor_top] using shuffle (⊤ : Sb P) (⊤ : Sb P) x y

lemma trio_tail (v : Sb (Y ⊗ₒ Z)) :
    trio P (.tensor (⊤ : Sb X) v) = .tensor ⊤ (duo P v) := by
  unfold trio three
  rw [← Sb.top_tensor_top P (P ⊗ₒ P), IsoA.trans_hom, Mor.seq_push,
    shuffle, Sb.top_tensor_top, IsoA.tensor_hom, IsoA.refl_hom,
    Sb.push_tensor, Mor.aid_push]
  rfl

lemma trio_vu (u : Sb (X ⊗ₒ Y)) :
    trio P (Tri.vu Z u) = Tri.vu _ (duo P u) := by
  unfold trio Tri.vu
  have h : (tAssoc P P P).hom.push ((⊤ : Sb (P ⊗ₒ P)).tensor ⊤) = ⊤ := by
    rw [Sb.top_tensor_top, Mor.push_top]; exact (tAssoc ..).hom_epic.range
  rw [← IsoA.push_eq_pull, ← h, ← Sb.push_tensor, ← Mor.seq_push,
    assoc_three, Mor.seq_push, shuffle, Sb.top_tensor_top, Mor.seq_push,
    Sb.push_tensor, Mor.aid_push, IsoA.push_eq_pull (tAssoc ..)]
  rfl

omit [TensorRightExact C] in
private lemma vh_eq (u : Sb (X ⊗ₒ Z)) :
    Tri.vh Y u = (flip X Z Y).hom.push (Tri.vu Y u) := by
  rw [IsoA.push_eq_pull]; simp [flip, Tri.vh, tBraid_inv]

private lemma trio_flip (u : Sb (X ⊗ₒ (Y ⊗ₒ Z))) :
    trio P ((flip ..).hom.push u) = (flip ..).hom.push (trio P u) := by
  unfold trio
  have h : (flip P P P).hom.push ⊤ = ⊤ := by
    rw [Mor.push_top]; exact (flip ..).hom_epic.range
  conv_lhs => rw [← h]
  rw [← Sb.push_tensor, ← Mor.seq_push, flip_three, Mor.seq_push]

lemma trio_vh (u : Sb (X ⊗ₒ Z)) :
    trio P (Tri.vh Y u) = Tri.vh _ (duo P u) := by
  rw [vh_eq, vh_eq, trio_flip, trio_vu]

end Passive
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
