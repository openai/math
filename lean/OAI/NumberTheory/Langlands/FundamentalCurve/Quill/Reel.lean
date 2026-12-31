module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Cast
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Shuttle

Moving constant wires out on the right. This makes the action on combined
names intelligible even without full compatibility with tensor product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open scoped Ac
open Simulation

variable {C D E : Ac.{0}} [Tensor C] [Tensor D] [Tensor E] [Abel E]
  (J : TFun C D) (i : TFun C E) (L : AF D E)

structure Reel where
  turn (a : D) (X : C) : IsoA (L (a ⊗ₒ J X)) (L a ⊗ₒ i X)
  nat {a b : D} {X Y : C} (f : Mor a b) (g : Mor X Y) :
    L.map (f ⊗ₐ J.map g) ≫ₐ (turn b Y).hom = (turn a X).hom ≫ₐ L.map f ⊗ₐ i.map g
  assoc (a : D) (X Y : C) :
    L.map ((tAssoc a (J X) (J Y)).hom ≫ₐ a ◁ₐ (J.mul X Y).hom) ≫ₐ
      (turn a _).hom ≫ₐ L a ◁ₐ (i.mul X Y).inv =
    (turn _ Y).hom ≫ₐ (turn a X).hom ▷ₐ _ ≫ₐ (tAssoc ..).hom

namespace Reel

variable {J i L} (r : Reel J i L)
variable {a b : D} {X Y : C}

omit [Abel E] in
theorem outer (f : Mor a b) (X : C) :
    L.map (f ▷ₐ J X) ≫ₐ (r.turn b X).hom = (r.turn a X).hom ≫ₐ L.map f ▷ₐ i X := by
  simpa using r.nat f (aid X)

omit [Abel E] in
theorem inner (a : D) (f : Mor X Y) :
    L.map (a ◁ₐ J.map f) ≫ₐ (r.turn a Y).hom = (r.turn a X).hom ≫ₐ L a ◁ₐ i.map f := by
  simpa using r.nat (aid a) f

variable (f : Mor a b)

abbrev Can (L : AF D E) (f : Mor a b) := (L.map f).range.quot

def cap (X : C) : Mor (L (b ⊗ₒ J X)) (Can L f ⊗ₒ i X) :=
  (r.turn b X).hom ≫ₐ (L.map f).range.proj ▷ₐ i X

theorem cap_nat (g : Mor X Y) :
    L.map (b ◁ₐ J.map g) ≫ₐ r.cap f Y =
      r.cap f X ≫ₐ Can L f ◁ₐ i.map g := by
  rw [cap,← Mor.seq_assoc,r.inner,cap,Mor.seq_assoc,Mor.seq_assoc,wr_seq_wl,wl_seq_wr]

theorem cap_assoc (X Y : C) :
    L.map ((tAssoc b (J X) (J Y)).hom ≫ₐ b ◁ₐ (J.mul X Y).hom) ≫ₐ
      r.cap f _ ≫ₐ Can L f ◁ₐ (i.mul X Y).inv =
    (r.turn _ Y).hom ≫ₐ (r.cap f X) ▷ₐ _ ≫ₐ (tAssoc ..).hom := by
  rw [cap,Mor.seq_assoc,wr_seq_wl,← wl_seq_wr (L.map f).range.proj,
    ← Mor.seq_assoc (r.turn b _).hom, ← Mor.seq_assoc, r.assoc]
  rw [cap,wr_seq]
  simp only [Mor.seq_assoc]
  rw [SemTensor.tAssoc_nat,SemTensor.tMap_aid]

def send (x : Cast J X) : Mor (L (b ⊗ₒ x.A)) (Can L f ⊗ₒ i X) :=
  L.map (b ◁ₐ x.f) ≫ₐ r.cap f X

def cut (x : Cast J X) := (r.send f x).range

variable [Abel C]

theorem push (g : Mor X Y) (x : Cast J X) :
    r.cut f ((castOps J).push g x) = (Can L f ◁ₐ i.map g).push (r.cut f x) := by
  change (L.map (b ◁ₐ (x.f ≫ₐ J.map g)) ≫ₐ r.cap f Y).range = _
  rw [wl_seq,L.map_seq,Mor.seq_assoc,r.cap_nat,← Mor.seq_assoc,Mor.range_seq]
  rfl

theorem plus (x y : Cast J X) :
    r.cut f ((castOps J).plus x y) = r.cut f x ⊔ r.cut f y := by
  let M := (tLeft b).seq L
  change (M.map (bip.desc x.f y.f) ≫ₐ r.cap f X).range = _
  rw [Mor.range_seq, splitRange, Mor.push_sup, ← Mor.range_seq, ← Mor.range_seq]
  rfl

theorem tandem (x : Cast J X) (y : Cast J Y) :
    L.map (tAssoc b x.A y.A).hom ≫ₐ r.send f ((castOps J).both x y) ≫ₐ
      Can L f ◁ₐ (i.mul X Y).inv =
    L.map (_ ◁ₐ y.f) ≫ₐ (r.turn _ Y).hom ≫ₐ (r.send f x) ▷ₐ _ ≫ₐ (tAssoc ..).hom := by
  change L.map _ ≫ₐ (L.map (b ◁ₐ (x.f ⊗ₐ y.f ≫ₐ _)) ≫ₐ _) ≫ₐ _ = _
  rw [Mor.seq_assoc,← Mor.seq_assoc (L.map _) (L.map _), ← L.map_seq]
  rw [wl_seq,← Mor.seq_assoc (tAssoc ..).hom, ← SemTensor.tAssoc_nat,Mor.seq_assoc ( _ ⊗ₐ y.f),
    L.map_seq, Mor.seq_assoc,r.cap_assoc]
  rw [← wl_seq_wr (_ ◁ₐ x.f), L.map_seq,Mor.seq_assoc,
    ← Mor.seq_assoc _ (r.turn ..).hom,r.outer,send,wr_seq]
  simp only [Mor.seq_assoc]

variable [TensorRightExact E]

omit [Abel C] in
theorem cap_epic (X : C) : (r.cap f X).Epic :=
  (r.turn ..).hom_epic.seq ((TensorRightExact.tRight_rightExact _).map_epic
    (L.map f).range.proj_epic)

theorem old (U : Sb X) :
    r.cut f ((castOps J).old U) = (tLeft (Can L f)).sub (i.toAF.sub U) := by
  change (L.map (b ◁ₐ J.map U.incl) ≫ₐ r.cap f X).range =
    (tLeft _).sub (i.map U.incl).range
  rw [r.cap_nat,(r.cap_epic f _).range_seq,
    (TensorRightExact.tLeft_rightExact _).sub_range]
  rfl

end Reel
end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
