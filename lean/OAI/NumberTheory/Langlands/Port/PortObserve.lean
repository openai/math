module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.ArithPort
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Observing amplified cuts (API)
-/

public section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith

variable {R : Arith} {A B : R.Bundle}

/-- Measurement invariance under bundle ports (rescaled). -/
class Observe : Prop where
  d_cut_of_slope {R : Arith} [R.Ambient] {A B : R.Bundle}
    (p : BPort A B) (hs : B.deg * A.rank = A.deg * B.rank) (hb : 0 < B.rank) (X : A.Cut) :
    B.d (p.cut X) = ((B.rank / A.rank : ℝ) : EReal) * A.d X
  len_sup_cut {R : Arith} [R.Ambient] {A B : R.Bundle} {v : R.Place}
    (p : BPort A B) (ha : 0 < A.rank)
    (s : Specialization v) [s.Good] (a b : ℝ) (e : v.Eval) (X Y : A.Cut) :
    e.len (s.sp a b B (p.cut X) ⊔ s.sp a b B (p.cut Y)).obj =
      (B.rank / A.rank) * e.len (s.sp a b A X ⊔ s.sp a b A Y).obj

export Observe (d_cut_of_slope len_sup_cut)

variable [Observe] [R.Ambient] (p : BPort A B)

theorem d_cut (hA : A.Neutral) (hB : B.Neutral) (hb : 0 < B.rank) (X : A.Cut) :
    B.d (p.cut X) = ((B.rank / A.rank : ℝ) : EReal) * A.d X :=
  p.d_cut_of_slope (by rw [hB.deg, hA.deg, zero_mul, zero_mul]) hb X

theorem height_cut (hA : A.Neutral) (hB : B.Neutral) (hb : 0 < B.rank) (X : A.Cut) :
    B.height (p.cut X) = ENNReal.ofReal (B.rank / A.rank) * A.height X := by
  apply EReal.coe_ennreal_injective
  rw [hB.coe_height, p.d_cut hA hB hb, EReal.coe_ennreal_mul, hA.coe_height,
    EReal.coe_ennreal_ofReal,
    max_eq_left (div_nonneg hb.le (show 0 ≤ A.rank from R.rank_nonneg _)), mul_neg]

open MeasureTheory

theorem eval_gap_cut (ha : 0 < A.rank) {v : R.Place}
    (s : Specialization v) [s.Good] (a b : ℝ) (μ : Measure v.Eval) (X Y : A.Cut) :
    (∫ e, e.len (s.sp a b B (p.cut X) ⊔ s.sp a b B (p.cut Y)).obj -
        e.len (s.sp a b B (p.cut Y)).obj ∂μ) = (B.rank / A.rank) *
      ∫ e, e.len (s.sp a b A X ⊔ s.sp a b A Y).obj - e.len (s.sp a b A Y).obj ∂μ := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun e => by
    dsimp only
    have h := p.len_sup_cut ha s a b e Y Y
    rw [sup_idem, sup_idem] at h
    rw [p.len_sup_cut ha, h, mul_sub])

end OAI.NumberTheory.Langlands.Port
