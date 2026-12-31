module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Wash
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Ledger

/-! Compare tensor bill with cost through a profile. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

namespace Ledger

variable [SlopeTensor B.R] {r : L.H.C → ℝ} (P : D.Ledger r)
    {M : L.H.C} {A : L.H.Bundle} {m : Mor A.obj M}
include P

omit [SlopeTensor B.R] in
lemma bill_extra (f : Gauge L.H) (e : m.Epic) :
    f.bill M - D.soak f M ≤
      A.rank * (f.mass - ∫ x, D.depth f x ∂eta L) := by
  have k := Gauge.size_cover (A := A) P.size.toIsTorsionSize e f.U.quot
  rw [P.eqn,P.eqn] at k
  unfold Gauge.bill soak mixing Gauge.mass depth
  rw [integral_div,integral_div,← sub_div,← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right k f.pos.le

lemma rental (f : Gauge L.H) (e : m.Epic) {p} (hp : InCone (eta L) p) :
    |f.bill M - D.fareAt M p| ≤ A.rank * D.fray f p := by
  have hn : 0 ≤ A.rank := L.H.rank_nonneg _
  rw [abs_le,fray]
  constructor
  · linarith only [(P.fare_lower (A := A) f e hp).trans (P.soak_le_bill ..),
      mul_le_mul_of_nonneg_left (P.stitch_mass f hp) hn]
  · linarith only [P.fare_upper (A := A) f e hp,P.bill_extra (A := A) f e,
      mul_le_mul_of_nonneg_left (P.stitch_le f hp) hn]

end Ledger
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
