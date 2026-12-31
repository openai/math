module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Roll
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.SbFactor

/-! # Left to right -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] {q : Quill R C}
  {E : Ac.{0}} [Tensor E] {i : TFun C E} {a b : q.D} {X Y : C}

open SemTensor

private theorem rsym (A B X : C) :
    (tBraid A B).hom ▷ₐ X ≫ₐ (tBraid B A).hom ▷ₐ X = aid _ := by
  rw [← wr_seq,tSymmetry,tMap_aid]

private theorem curl [Abel C] (A B X : C) :
    (tBraid A B).hom ▷ₐ X ≫ₐ (tAssoc ..).hom ≫ₐ
      (tBraid B _).hom ≫ₐ (tBraid A X).hom ▷ₐ B ≫ₐ (tAssoc ..).hom =
    (tBraid (A ⊗ₒ B) X).hom := by
  apply ((tBraid X (A ⊗ₒ B)).hom_monic.seq (tAssoc ..).hom_monic).cancel.mp
  simp only [Mor.seq_assoc]
  rw [raₐ% tSymmetry (A ⊗ₒ B) X, tHexagon X A B, raₐ% rsym A X B,
    raₐ% tHexagon B A X, raₐ% rsym A B X,
    ← wl_seq,tSymmetry,tMap_aid,Mor.seq_aid]

variable [Abel C]

private def toe (A B X : C) :=
  (tBraid B (A ⊗ₒ X)).hom ≫ₐ (tBraid A X).hom ▷ₐ B ≫ₐ (tAssoc ..).hom

theorem mixed_rolling {p : q.Ink} (h : Mixed p) : p.Rolling := by
  intro a X
  have m : (toe (q.P a) p.B X).Monic :=
    (tBraid ..).hom_monic.seq (((tRight _).iso (tBraid ..)).hom_monic.seq (tAssoc ..).hom_monic)
  apply m.push_injective
  rw [← Mor.range_seq,← Mor.range_seq]
  refine Eq.trans ?_ ((h X a).trans ?_)
  · have e : p.back (a ⊗ₒ q.J X) ≫ₐ toe (q.P a) p.B X =
        p.L.map (tBraid ..).hom ≫ₐ p.e (q.J X ⊗ₒ a) ≫ₐ (tAssoc X (q.P a) p.B).hom := by
      rw [← Mor.seq_assoc (p.L.map _),p.nat,Pigment.back,toe,Mor.seq_assoc]
      erw [raₐ% tSymmetry (q.P a ⊗ₒ X) p.B]
      rw [Mor.seq_assoc]; rfl
    rw [e]
    exact (p.L.iso (tBraid ..)).hom_epic.range_seq _
  · have e : p.wide a X ≫ₐ toe (q.P a) p.B X =
        (tBraid (p.L a) X).hom ≫ₐ X ◁ₐ p.e a := by
      change (((p.e a ≫ₐ (tBraid ..).hom) ▷ₐ X) ≫ₐ ((tAssoc ..).hom ≫ₐ _ ◁ₐ aid _)) ≫ₐ _ = _
      rw [tMap_aid,Mor.seq_aid,toe,wr_seq]
      simp only [Mor.seq_assoc]
      erw [curl (q.P a) p.B X,tBraid_nat]
    rw [e]
    exact ((tBraid ..).hom_epic.range_seq _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
