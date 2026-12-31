module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TaxKit.Tax
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LinkSp
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Period.LevyConvex
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DueTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor

/-!
# Building the tax kit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Compatible R]
variable {A B : Reg R} {v : R.Place} {T : ℝ} [v.canSpec.Good]
variable (p : Period v T)
include p

private lemma levy_pad (F : BS A) (B : Reg R) :
    levy v T (B ⊗ᵣ A).b ((0 : BS B) ⊗ₛ F).s = B.b.rank * levy v T A.b F.s := by
  unfold levy sp
  simp_rw [BS.ge_zero_tensor]
  dsimp only [Reg.tensor]
  simp_rw [Specialization.sp_rgt,
    p.dueMin_rgt B.neutral A.neutral, MeasureTheory.integral_const_mul]

variable [Excess R]

private lemma levy_mv (F : BS A) (e : Link A B) :
    levy v T B.b (F.mv e).s = levy v T A.b F.s := by
  have ge (t : ℝ) : (F.mv e).s.ge t = e.iso.hom.push (F.s.ge t) := rfl
  unfold levy
  simp_rw [ge, e.sp_push, p.dueMin_iso A.neutral B.neutral]

theorem taxKit [Complete R] : TaxKit v T where
  lip {A} F G := by
    unfold BS.tax tax BS.d₁ Score.nd1
    rw [← sub_div, A.rk_top]
    refine (div_le_div_of_nonneg_right (p.levy_lip A.neutral F.l1 G.l1)
      (mul_pos p.pos A.pos).le).trans_eq ?_
    exact mul_div_mul_left _ _ p.pos.ne'
  mv F e := by
    unfold BS.tax tax
    rw [levy_mv p, e.rank]
  pad F B := by
    unfold BS.tax tax
    rw [levy_pad p, Reg.rank_tensor, mul_left_comm T]
    exact mul_div_mul_left _ _ B.pos.ne'
  ind {A} X := by
    unfold BS.tax tax
    rw [BS.ind_s, p.levy_ind A.neutral]
  free {A F} h := by
    unfold BS.tax tax
    rw [p.levy_free A.neutral h, zero_div]
  scale {A} F r hr := by
    unfold BS.tax tax
    rw [BS.scale_s, p.levy_scale A.neutral _ hr, mul_div_assoc]
  add {A F G} h := by
    unfold BS.tax tax
    rw [BS.add_s, ← add_div]
    exact div_le_div_of_nonneg_right (p.levy_add A.neutral F.bd G.bd h)
      (mul_pos p.pos A.pos).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
