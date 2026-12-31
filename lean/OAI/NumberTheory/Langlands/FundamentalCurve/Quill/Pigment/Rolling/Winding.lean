module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Reel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Roll
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Shuttle by rolling up a pigment -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] {q : Quill R C}
  {E : Ac.{0}} [Tensor E] {i : TFun C E} {a b : q.D} {X Y : C}

namespace Pigment.Rolling

open CategoryTheory.Langlands

variable [Abel E] [TensorExact E] {s : q.Pigment i} (h : s.Rolling)

def turn (a : q.D) (X : C) : IsoA (s.L (a ⊗ₒ q.J X)) (s.L a ⊗ₒ i X) :=
  (s.back_mono _).iso (s.wide_mono ..) (h a X)

theorem turn_wide (a : q.D) (X : C) :
    (h.turn a X).hom ≫ₐ s.wide a X = s.back (a ⊗ₒ q.J X) :=
  Mor.Monic.iso_hom _ _ _

private theorem pentagon (a : q.D) (X Y : C) :
    s.L.map ((tAssoc a (q.J X) (q.J Y)).hom ≫ₐ a ◁ₐ (q.jMul X Y).hom) ≫ₐ
      (h.turn a (X ⊗ₒ Y)).hom =
    (h.turn _ Y).hom ≫ₐ (h.turn a X).hom ▷ₐ _ ≫ₐ
      (tAssoc ..).hom ≫ₐ s.L a ◁ₐ (i.mul X Y).hom := by
  apply (s.wide_mono ..).cancel.mp
  simp only [Mor.seq_assoc,h.turn_wide]
  rw [s.back_nat,← s.wide_assoc, ← Mor.seq_assoc ((h.turn a X).hom ▷ₐ _),
    ← wr_seq, h.turn_wide]
  change s.back ((a ⊗ₒ q.J X) ⊗ₒ q.J Y) ≫ₐ s.B ◁ₐ i.map ((tAssoc (q.P a) X Y).hom ≫ₐ
    aid (q.P a) ⊗ₐ aid (X ⊗ₒ Y)) = _
  rw [SemTensor.tMap_aid, Mor.seq_aid]
  erw [← h.turn_wide, wide,Mor.seq_assoc,Mor.seq_assoc]
  rfl

def reel : Reel q.JT i s.L where
  turn := h.turn
  nat f g := by
    apply (s.wide_mono ..).cancel.mp
    rw [Mor.seq_assoc,h.turn_wide,s.back_nat,Mor.seq_assoc,s.wide_nat,
      ← Mor.seq_assoc (h.turn ..).hom,h.turn_wide]
    rfl
  assoc a X Y := by
    rw [← Mor.seq_assoc]
    erw [h.pentagon]
    simp [Mor.seq_assoc, ← wl_seq]

end Pigment.Rolling
end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
