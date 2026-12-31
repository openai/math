module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Roll
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Adding a wire across a stroke -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] {q : Quill R C}
  {E : Ac.{0}} [Tensor E] {i : TFun C E} {a b : q.D} {X Y : C}
variable [Abel C] [Abel E] {p : q.Ink} {s : q.Pigment i} (v : Stroke p s)
  {ρ : ℝ}

namespace Stroke

def wash (X : C) : Mor (i (p.B ⊗ₒ X)) (s.B ⊗ₒ i X) :=
  (i.mul ..).inv ≫ₐ v.tint ▷ₐ i X

theorem wash_back (a : q.D) :
    i.map (p.back a) ≫ₐ v.wash (q.P a) = v.give a ≫ₐ s.back a := by
  have h :
      i.map (tBraid (q.P a) p.B).hom ≫ₐ (i.mul ..).inv =
      (i.mul ..).inv ≫ₐ (tBraid ..).hom := by
    apply (i.mul ..).hom_epic.cancel.mp
    rw [raₐ% i.braid]
    simp
  rw [Pigment.back,Pigment.back,wash, AF.map_seq,Mor.seq_assoc,
    ← Mor.seq_assoc (v.give _), v.stamp]
  erw [raₐ% h]
  simp only [Mor.seq_assoc]
  rw [SemTensor.tBraid_nat]

private theorem wash_spool (X Y : C) :
    (i.mul ..).hom ≫ₐ i.map (tAssoc p.B X Y).hom ≫ₐ v.wash (X ⊗ₒ Y) =
    v.wash X ▷ₐ i Y ≫ₐ spool i s.B X Y := by
  apply (((tRight (i Y)).iso (i.mul p.B X)).hom_epic.cancel.mp)
  change (i.mul ..).hom ▷ₐ _ ≫ₐ _ = (i.mul ..).hom ▷ₐ _ ≫ₐ _
  rw [raₐ% i.assoc, ← Mor.seq_assoc (_ ▷ₐ _) (v.wash X ▷ₐ _), ← wr_seq]
  unfold wash spool
  simp
  rw [raₐ% SemTensor.tAssoc_nat v.tint _ _,SemTensor.tMap_aid,wl_seq_wr,wr_seq_wl]

theorem wash_wide (a : q.D) (X : C) :
    (i.mul ..).hom ≫ₐ i.map (p.wide a X) ≫ₐ v.wash (q.P a ⊗ₒ X) =
      v.give a ▷ₐ i X ≫ₐ s.wide a X := by
  have e : p.wide a X = p.back a ▷ₐ X ≫ₐ (tAssoc ..).hom := by
    change _ ≫ₐ (_ ≫ₐ _ ◁ₐ aid _) = _
    rw [SemTensor.tMap_aid,Mor.seq_aid]
    rfl
  erw [e,i.map_seq,Mor.seq_assoc,← raₐ% i.mul_nat_right, v.wash_spool,
    ← Mor.seq_assoc, ← wr_seq,v.wash_back,wr_seq,Mor.seq_assoc]
  rfl

end Stroke
end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
