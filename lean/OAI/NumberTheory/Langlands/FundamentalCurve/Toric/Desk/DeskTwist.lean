module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExtractSpec
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TracerAxis
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI

/-!
# Desk ray translation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp OC

namespace Desk
variable (D : Desk)

abbrev T (a : ℝ) := (D.H a).twist D.S D.c

lemma translation [TwistAPI] [AxesAPI] {a : ℝ} (ha : 0 ≤ a) :
    (D.H a).Translation D.S D.c :=
  TwistAPI.translation (AxesAPI.law D.r ha) D.good D.c

lemma traced [TwistAPI] [AxesAPI] [RawAPI] {a : ℝ} (ha : 0 ≤ a) :
    Tracer.Traced D.r D.S.v (bin D.s a) (rayTrack D.S D.s a D.c) (asFrame (D.T a)) :=
  rayTraced D.r ha (D.translation ha).gauge

def mulRay (g : D.G) : ℝ := D.c * D.S.δ g

def fee (d : ℝ) (g : D.G) : ℝ := D.mulRay g * d
def toll (d : ℝ) : D.B.R.Twist := Arith.manyTwist D.S.v (D.fee d)

lemma toll_free (d) : (D.toll d).deg = 0 := by
  let := Fintype.ofFinite D.G
  simp only [toll, Arith.deg_manyTwist, fee, mulRay, D.good.weight,
    ← Finset.mul_sum, ← Finset.sum_mul, D.good.balance, mul_zero, zero_mul]

def high (d : ℝ) : D.B.R.Twist :=
  Arith.manyTwist D.S.v (D.fee 0 ⊔ D.fee d)

lemma upper [TwistAPI] [AxesAPI] {a : ℝ} (ha : 0 ≤ a) :
    (D.T a).Budget (D.E a) (aid _) (D.high a) := by
  have := upper_slice D.r (D.translation ha).gauge le_rfl ha le_rfl
  rw [slice_full] at this
  exact this

lemma high_deg {d} (hd : 0 ≤ d) : (D.high d).deg = (D.high 1).deg * d := by
  let := Fintype.ofFinite D.G
  simp only [high, Arith.deg_manyTwist, Pi.sup_apply, fee, mul_zero, mul_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, max_mul_of_nonneg _ _ hd, zero_mul]

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
