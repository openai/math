module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Pigment
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Appending a wire -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] {q : Quill R C}
  {E : Ac.{0}} [Tensor E] {i : TFun C E} {a b : q.D} {X Y : C}

def spool (i : TFun C E) (B : E) (X Y : C) :
    Mor ((B ⊗ₒ i X) ⊗ₒ i Y) (B ⊗ₒ i (X ⊗ₒ Y)) :=
  (tAssoc ..).hom ≫ₐ B ◁ₐ (i.mul X Y).hom

variable (i)

theorem spool_iso (B : E) (X Y : C) : (spool i B X Y).IsIso :=
  (tAssoc ..).hom_isIso.seq ((tLeft B).iso (i.mul X Y)).hom_isIso

theorem spool_nat {X' Y' : C} {B B' : E} (u : Mor B B') (f : Mor X X') (g : Mor Y Y') :
    (u ⊗ₐ i.map f) ⊗ₐ i.map g ≫ₐ spool i B' X' Y' =
      spool i B X Y ≫ₐ u ⊗ₐ i.map (f ⊗ₐ g) := by
  unfold spool
  rw [← Mor.seq_assoc, SemTensor.tAssoc_nat]
  simp only [Mor.seq_assoc, tMap_seq_tMap, i.mul_nat, Mor.seq_aid,Mor.aid_seq]

private theorem rear (B A Y Z : E) (h : Mor Y Z) :
    (tAssoc B A Y).hom ≫ₐ B ◁ₐ (A ◁ₐ h) =
      (B ⊗ₒ A) ◁ₐ h ≫ₐ (tAssoc B A Z).hom := by
  rw [← SemTensor.tAssoc_nat,SemTensor.tMap_aid]

theorem spool_assoc (B : E) (X Y Z : C) :
    spool i B X Y ▷ₐ i Z ≫ₐ spool i B _ Z ≫ₐ B ◁ₐ i.map (tAssoc X Y Z).hom =
      (tAssoc ..).hom ≫ₐ _ ◁ₐ (i.mul Y Z).hom ≫ₐ spool i B X _ := by
  unfold spool
  rw [wr_seq]
  simp only [Mor.seq_assoc]
  rw [raₐ% SemTensor.tAssoc_nat (aid B) _ _, ← wl_seq, ← wl_seq]
  rw [i.assoc,wl_seq,wl_seq,raₐ% SemTensor.tPentagon B _ _ _,raₐ% rear B _ _ _ _]

namespace Pigment

open CategoryTheory.Langlands

variable [Abel E] {i} (s : q.Pigment i)

def back (a : q.D) : Mor (s.L a) (s.B ⊗ₒ i (q.P a)) := s.e a ≫ₐ (tBraid ..).hom

theorem back_mono (a : q.D) : (s.back a).Monic :=
  (s.mono a).seq (tBraid ..).hom_monic

theorem back_nat (f : Mor a b) :
    s.L.map f ≫ₐ s.back b = s.back a ≫ₐ s.B ◁ₐ i.map (q.P.map f) := by
  rw [back,← Mor.seq_assoc,s.nat, Mor.seq_assoc, SemTensor.tBraid_nat,back,Mor.seq_assoc]

def wide (a : q.D) (X : C) :=
  s.back a ▷ₐ i X ≫ₐ spool i s.B (q.P a) X

theorem wide_mono [TensorExact E] (a : q.D) (X : C) : (s.wide a X).Monic :=
  ((TensorExact.tRight_exact _).map_monic (s.back_mono a)).seq (spool_iso ..).monic

theorem wide_nat (f : Mor a b) (g : Mor X Y) :
    s.L.map f ⊗ₐ i.map g ≫ₐ s.wide b Y =
      s.wide a X ≫ₐ s.B ◁ₐ i.map ((q.P.map f) ⊗ₐ g) := by
  rw [wide,wide,Mor.seq_assoc,← spool_nat, ← Mor.seq_assoc, ← Mor.seq_assoc]
  rw [tMap_seq_tMap,tMap_seq_tMap,s.back_nat,Mor.seq_aid,Mor.aid_seq]

def Rolling : Prop :=
  ∀ (a : q.D) (X : C), (s.back (a ⊗ₒ q.J X)).range = (s.wide a X).range

omit [Abel E] in
private theorem front {A D : E} (h : Mor A D) (Y Z : E) :
    ((h ▷ₐ Y) ▷ₐ Z) ≫ₐ (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ h ▷ₐ _ := by
  rw [SemTensor.tAssoc_nat,SemTensor.tMap_aid]

theorem wide_assoc (a : q.D) (X Y : C) :
    s.wide a X ▷ₐ i Y ≫ₐ spool i s.B _ Y ≫ₐ
      s.B ◁ₐ i.map (tAssoc (q.P a) X Y).hom =
    (tAssoc ..).hom ≫ₐ _ ◁ₐ (i.mul X Y).hom ≫ₐ s.wide a _ := by
  unfold wide
  rw [wr_seq,Mor.seq_assoc,spool_assoc,raₐ% front (s.back a) _ _,
    raₐ% wr_seq_wl (s.back a) _,raₐ% wl_seq_wr (s.back a) _]

end Pigment
end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
