module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Scan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Sq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.Sq.SqLength
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Interval lifts through a realization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
open WireSys
open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {C : Ac} [Tensor C] {S : WireSys C} {F : TFun C R.G}
  (g : S.EmbOver F R.wireSys)
  {X Y : C} {N : R.N} (q : Sq (R.ofN N).gen (F X))

structure Auxiliary (F : TFun C R.G) (Y : C) where
  M : R.N
  e : IsoA (F Y) (R.ofN M).gen

variable (a : Auxiliary F Y)

def Auxiliary.dbl : Auxiliary F (Y ⊗ₒ Y) := ⟨a.M ⊗ₒ a.M, scanDbl a.e⟩

def liftCell (x : S.pred X) : R.wires.pred N := q.pull (g x)

def liftCut (x : S.pred (X ⊗ₒ Y)) : R.wires.pred (N ⊗ₒ a.M) :=
  (q.tensor (.refl _)).pull (scan g X a.e x)

lemma dist_liftCell (x y : S.pred X) :
    dist (liftCell g q x) (liftCell g q y) = dist x y :=
  (q.dist_pull _ _).trans (g.dist_app x y)

lemma dist_liftCut (x y : S.pred (X ⊗ₒ Y)) :
    dist (liftCut g q a x) (liftCut g q a y) = dist x y :=
  ((q.tensor _).dist_pull _ _).trans (dist_scan g a.e x y)

include g in
lemma mass_aux : R.wires.mass a.M = S.mass Y := by
  rw [g.mass_eq]
  exact R.wireSys.mass_iso a.e.symm

lemma liftCut_inf (x y : S.pred (X ⊗ₒ Y)) :
    liftCut g q a (x ⊓ y) = liftCut g q a x ⊓ liftCut g q a y := by
  unfold liftCut
  erw [map_inf, Sq.pull_inf]

lemma liftCut_sup (x y : S.pred (X ⊗ₒ Y)) :
    liftCut g q a (x ⊔ y) = liftCut g q a x ⊔ liftCut g q a y := by
  unfold liftCut
  erw [map_sup, Sq.pull_sup]

lemma liftCut_cyl (x : S.pred X) :
    liftCut g q a (S.ten.cyl Y x) = R.wires.ten.cyl a.M (liftCell g q x) := by
  erw [liftCut, scan_cyl, TensorPP.ofCategory_cyl, pull_cyl, wires_cyl]
  rfl

private lemma map_assoc (N M : R.N) (x : R.wires.pred ((N ⊗ₒ M) ⊗ₒ M)) :
    R.wires.map (tAssoc N M M).hom x =
      (tAssoc (R.ofN N).gen (R.ofN M).gen (R.ofN M).gen).hom.push x := by
  erw [← Bundle.map_tAssoc_hom]
  rfl

private lemma map_swap (N M : R.N) (x : R.wires.pred (N ⊗ₒ M ⊗ₒ M)) :
    R.wires.map (N ◁ₐ (tBraid M M).hom) x =
      ((R.ofN N).gen ◁ₐ (tBraid (R.ofN M).gen (R.ofN M).gen).hom).push x := by
  erw [← Bundle.map_tBraid_hom, ← Bundle.map_aid (R.ofN N), ← Bundle.map_tensor]
  rfl

lemma liftCut_cyl12 (x : S.pred (X ⊗ₒ Y)) :
    liftCut g q a.dbl (S.ten.cyl12 Y x) = R.wires.ten.cyl12 a.M (liftCut g q a x) := by
  dsimp only [liftCut, Auxiliary.dbl]
  erw [scan_cyl12, TensorPP.cyl12, TensorPP.ofCategory_cyl,
    TensorPP.cyl12, wires_cyl, map_assoc]
  exact pull_cyl12 (W := (R.ofN a.M).gen) q (scan g X a.e x)

lemma liftCut_cyl13 (x : S.pred (X ⊗ₒ Y)) :
    liftCut g q a.dbl (S.ten.cyl13 Y x) = R.wires.ten.cyl13 a.M (liftCut g q a x) := by
  conv_rhs => rw [TensorPP.cyl13]
  erw [← liftCut_cyl12]
  dsimp only [liftCut, Auxiliary.dbl]
  erw [scan_cyl13, scan_cyl12, map_swap]
  exact pull_whisker q (tBraid ..) _

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
