module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Lift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Book
public import OAI.NumberTheory.Langlands.WireSys.Fees.Fee

/-!
# Charge continuous fees on interval lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
open MeasureTheory Set Filter _root_.Topology Meter WireSys
open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {C : Ac} [Tensor C] {S : WireSys C} {F : TFun C R.G}
  (g : S.EmbOver F R.wireSys)
  {X Y : C} {N : R.N} (q : Sq (R.ofN N).gen (F X))

private lemma polar (D : S.Fees) (x : S.pred (X ⊗ₒ Y)) :
    let a := S.ten.cyl12 Y x
    let b := S.ten.cyl13 Y x
    D.fee (a ⊓ b) + D.fee (a ⊔ b) ≤ 2 * D.fee x * S.mass Y := by
  intro a b
  rw [add_comm]
  apply (D.fee.submod ..).trans
  dsimp only [a, b]
  erw [TensorPP.cyl13, D.map_iso ((IsoA.refl X).tensor (tBraid Y Y)), TensorPP.cyl12,
    D.map_iso, D.cyl, ← two_mul, mul_assoc]

def priceBook (D : R.wires.Fees) : Book S X where
  Rep := Auxiliary F
  L x := D.fee (liftCell g q x)
  fee a x := D.fee (liftCut g q a x)
  dbl := Auxiliary.dbl
  lip x y := by
    rw [← dist_liftCell g q, dist_eq_rdist, sub_le_iff_le_add']
    exact D.fee.lip ..
  fee_lip a x y := by
    rw [← dist_liftCut g q a, dist_eq_rdist, sub_le_iff_le_add']
    exact D.fee.lip ..
  cyl a x := by rw [liftCut_cyl, D.cyl, mass_aux g]
  polar a x := by
    simp only [liftCut_inf, liftCut_sup, liftCut_cyl12, liftCut_cyl13]
    rw [← mass_aux g a]
    exact polar ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
