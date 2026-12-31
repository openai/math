module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Return
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Printable
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Cross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge

/-!
# Relative specialization gap via strip cost
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith

variable {R : Arith} {v : R.Place} [v.canSpec.Good] {t ε : ℝ} {A B : R.Bundle}

lemma mirror_close {e : IsoA A.gen B.gen} (h : v.Mirror A B e) (X Y : A.Cut) :
    CloseTo v t A X Y ε ↔ CloseTo v t B (e.hom.push X) (e.hom.push Y) ε := by
  have hm := (h.printIso (-t) 0).hom_monic
  have mr U : rk ((h.printIso (-t) 0).hom.push U) = rk U :=
    R.deg_push_of_monic hm U
  rw [close_iff, close_iff]
  unfold sp
  rw [← v.canSpec.mirror_sp _ _ h, ← v.canSpec.mirror_sp _ _ h, ← hm.push_inf, mr, mr]

lemma close_cost (ht : 0 ≤ t) (X Y : A.Cut) (hx : A.Rational X) :
    CloseTo v t A X Y ε ↔
      A.d X + (v.weight * (-ε * t * R.rank X.obj) : ℝ) ≤
        (v.canSpec.strip (-t) 0 A Y).form.d X := by
  rw [Specialization.strip, v.canSpec.d_grow]
  rw [← EReal.coe_toReal (A.d_ne_top X) (Bundle.d_ne_bot.mpr hx),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ v.weight_pos]
  unfold CloseTo sp
  rw [Specialization.len_sp, width, zero_sub, neg_neg, max_eq_left ht,
    min_eq_left (neg_nonpos.mpr ht)]
  constructor <;> intro h <;> linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
