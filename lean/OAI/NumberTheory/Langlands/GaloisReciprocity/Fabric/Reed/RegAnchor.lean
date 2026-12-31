module

public import OAI.NumberTheory.Langlands.DegreeCylinder
public import OAI.NumberTheory.Langlands.Degree.DegreeReg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ProfitTensor
import OAI.NumberTheory.Langlands.DegreeReverse

/-!
# Regularized degree estimate on cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections

variable {R : Arith} [R.Ambient] (A : R.Bundle)

open scoped NNReal
open MeasureTheory

private theorem reg_pin (X : A.Cut) (r : ℝ≥0) :
    A.degree.reg r X = A.degree.pinProfit X X r 0 := by
  apply EReal.coe_injective
  rw [Degree.coe_pinProfit, Degree.coe_reg _ r.coe_nonneg]
  congr with x
  rw [Degree.net, zero_mul, EReal.coe_zero, sub_zero,
    add_comm (gap X x), ← rdist, mul_neg, EReal.coe_neg]
  rfl

theorem reg_tensor (X : A.Cut) {B : R.Bundle} (hn : B.Neutral) (hr : B.rank = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (A.tensor B).degree.reg t (X.tensor ⊤) ≤ A.degree.reg t X := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ≥0, t = r := ⟨⟨_, ht⟩, rfl⟩
  have hp := IndepPair.pinUpper_of_tilt (a := X) (b := X) fun u => A.tiltUpper B _ _
  have h := hp r (0 + r)
  rw [Degree.call_conv_eq] at h
  have m : B.degree.hn.law = Measure.dirac 0 := by
    change B.slope = _
    rw [hn.slope_dirac, hr, ENNReal.ofReal_one, one_smul]
  rw [m, integral_dirac, sub_zero] at h
  have rb : rk (⊤ : B.Cut) = 1 := by
    rw [Sb.rk_top]; exact hr
  rw [reg_pin, reg_pin, Sb.tensor_top, ← Sb.pair_left, Degree.pinProfit, Degree.pinProfit,
    IndepPair.rk_left, rb, mul_one]
  exact sub_le_sub_right h _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
