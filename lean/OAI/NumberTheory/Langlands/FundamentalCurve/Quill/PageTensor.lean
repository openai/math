module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Page
import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild

/-! # Tensors of pages -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] (q : Quill R C)

abbrev join (a b : q.D) : q.D :=
  q.spell (q.P a ⊗ₒ q.P b) (q.U a ⊗ₒ q.U b) (q.i a ⊗ₐ q.i b ≫ₐ (q.F.mul ..).hom) (by
    rw [← wr_seq_wl]
    exact (((q.ok a).whiskerRight _).seq ((q.ok b).whiskerLeft _)).seq
      (q.F.mul ..).hom_isIso.satMono)

abbrev start : q.D := q.spell _ _ q.F.unit.hom q.F.unit.hom_isIso.satMono

theorem i_join (a b : q.D) :
    q.i (q.join a b) = q.i a ⊗ₐ q.i b ≫ₐ (q.F.mul ..).hom := rfl

theorem i_start : q.i q.start = q.F.unit.hom := rfl

def map {a b c d : q.D} (f : Mor a b) (g : Mor c d) : Mor (q.join a c) (q.join b d) :=
  q.arr (q.P.map f ⊗ₐ q.P.map g) (q.U.map f ⊗ₐ q.U.map g) (by
    rw [q.i_join, q.i_join, ← Mor.seq_assoc, tMap_seq_tMap, q.natural, q.natural,
      ← tMap_seq_tMap, Mor.seq_assoc, q.F.mul_nat, Mor.seq_assoc])

private theorem tmr {E : Ac} [Tensor E] {a b c d e : E}
    (f : Mor a b) (g : Mor b c) (h : Mor d e) :
    (f ≫ₐ g) ⊗ₐ h = f ⊗ₐ h ≫ₐ g ▷ₐ _ := by rw [tMap_seq_tMap, Mor.seq_aid]

private theorem tml {E : Ac} [Tensor E] {a b c d e : E}
    (f : Mor a b) (g : Mor c d) (h : Mor d e) :
    f ⊗ₐ (g ≫ₐ h) = f ⊗ₐ g ≫ₐ _ ◁ₐ h := by rw [tMap_seq_tMap, Mor.seq_aid]

def assoc (a b c : q.D) : IsoA (q.join (q.join a b) c) (q.join a (q.join b c)) :=
  q.link (tAssoc ..) (tAssoc ..) (by
    simp only [q.i_join]
    rw [tmr, tml]
    simp only [Mor.seq_assoc]
    rw [q.F.assoc, ← Mor.seq_assoc, ← tAssoc_nat, Mor.seq_assoc])

def braid (a b : q.D) : IsoA (q.join a b) (q.join b a) :=
  q.link (tBraid ..) (tBraid ..) (by
    rw [q.i_join, q.i_join, ← Mor.seq_assoc, ← tBraid_nat, Mor.seq_assoc, ← q.F.braid, Mor.seq_assoc])

def lunit (a : q.D) : IsoA (q.join q.start a) a :=
  q.link (tLUnit _) (tLUnit _) (by
    rw [q.i_join, q.i_start, ← wl_seq_wr, Mor.seq_assoc, Mor.seq_assoc, q.F.lunit, tLUnit_nat])

def runit (a : q.D) : IsoA (q.join a q.start) a :=
  q.link (tRUnit _) (tRUnit _) (by
    rw [q.i_join, q.i_start, ← wr_seq_wl, Mor.seq_assoc, Mor.seq_assoc, q.F.runit, tRUnit_nat])

instance : SemTensor q.D where
  tObj := q.join
  tMap := q.map
  tAssoc := q.assoc
  tBraid := q.braid
  tMap_aid a b := q.ext (tMap_aid (q.P a) (q.P b))
  tMap_seq f g h k := q.ext (tMap_seq (q.P.map f) (q.P.map g) (q.P.map h) (q.P.map k))
  add_tMap f g h := q.ext (add_tMap (q.P.map f) (q.P.map g) (q.P.map h))
  tMap_add f g h := q.ext (tMap_add (q.P.map f) (q.P.map g) (q.P.map h))
  tAssoc_nat f g h := q.ext (tAssoc_nat (q.P.map f) (q.P.map g) (q.P.map h))
  tBraid_nat f g := q.ext (tBraid_nat (q.P.map f) (q.P.map g))
  tPentagon a b c d := q.ext (tPentagon (q.P a) (q.P b) (q.P c) (q.P d))
  tSymmetry a b := q.ext (tSymmetry (q.P a) (q.P b))
  tHexagon a b c := q.ext (tHexagon (q.P a) (q.P b) (q.P c))

instance : Tensor q.D where
  tUnit := q.start
  tLUnit := q.lunit
  tRUnit := q.runit
  tLUnit_nat f := q.ext (tLUnit_nat (q.P.map f))
  tRUnit_nat f := q.ext (tRUnit_nat (q.P.map f))
  tTriangle a b := q.ext (tTriangle (q.P a) (q.P b))

theorem i_tensor (a b : q.D) :
    q.i (a ⊗ₒ b) = q.i a ⊗ₐ q.i b ≫ₐ (q.F.mul ..).hom := rfl

abbrev PT : TFun q.D C where
  toAF := q.P
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

abbrev UT : TFun q.D R.C where
  toAF := q.U
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

theorem i_full (X : C) : q.i (q.J X) = aid (q.F X) := rfl

def jMul (X Y : C) : IsoA (q.J X ⊗ₒ q.J Y) (q.J (X ⊗ₒ Y)) :=
  q.link (IsoA.refl _) (q.F.mul X Y) (by
    rw [q.i_tensor, q.i_full, q.i_full, q.i_full, tMap_aid, Mor.aid_seq,
      IsoA.refl_hom, AF.map_aid]
    rfl)

def jUnit : IsoA (tUnit q.D) (q.J (tUnit C)) :=
  q.link (IsoA.refl _) q.F.unit (by rw [q.i_full, IsoA.refl_hom, AF.map_aid]; rfl)

abbrev JT : TFun C q.D where
  toAF := q.J
  mul := q.jMul
  unit := q.jUnit
  mul_nat f g := by exact q.ext (StrictTFun.mul_nat (m := f ⊗ₐ g) rfl)
  assoc X Y Z := by exact q.ext (StrictTFun.assoc (X := X) (Y := Y) (Z := Z) rfl)
  braid X Y := by exact q.ext (StrictTFun.braid (m := (tBraid X Y).hom) rfl)
  lunit X := by exact q.ext (StrictTFun.lunit (X := X) rfl)
  runit X := by exact q.ext (StrictTFun.runit (X := X) rfl)

theorem inc_tensor (a b : q.D) :
    q.inc (a ⊗ₒ b) = q.inc a ⊗ₐ q.inc b ≫ₐ (q.JT.mul (q.P a) (q.P b)).hom := by
  apply q.ext
  change aid (q.P a ⊗ₒ q.P b) = aid _ ⊗ₐ aid _ ≫ₐ aid _
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
