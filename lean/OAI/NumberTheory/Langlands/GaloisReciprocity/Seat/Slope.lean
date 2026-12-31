module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SlopeAPI.Slope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Extend
import OAI.NumberTheory.Langlands.Profile.Lower

/-!
# Proof of slot slope bound

Pass Jordan slot to lower semicontinuous representative, apply P1 kernel
slope theorem, tensor to preserve capacity zero at given slope.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections OrderDual

public theorem slope_proof [HaveTapeSource] [KernelAPI] [Arith.ChargeTensorAPI] :
    SlopeAPI where
  bound := by
    intro R _ K S s C hc w hw F hf X hx
    have h : (S.t.T w).degree.capacity (S.l.kernel w F.lower) F.lower.moment = 0 :=
      s.phase.source_good.regular.slope F.lowerSemicontinuous_lower hw
    have hm : F.lower.moment = F.moment :=
      MeasureTheory.integral_congr_ae (hf.lower_ae_eq.mono fun _ h => congrArg (_ * ·) h)
    rw [hm] at h
    have cap : (S.ET C w).degree.capacity (S.slot C w F.lower).ofDual F.moment = 0 :=
      (hc.capacity_tRight _ _ _).trans (by rw [h, mul_zero])
    have le : S.slot C w F.lower ≤ S.slot C w F :=
      (tRight _).sub_mono ((s.phase.label.kernel_laws s.phase.tape hw).of_ae_le hf.lower_ae_eq.le)
    have h := (S.ET C w).degree.reward_le_capacity F.moment
      (show X.ofDual ≤ (S.slot C w F.lower).ofDual from le.trans hx)
    rw [cap, EReal.coe_zero] at h
    have t : (S.t.T w).rank = S.t.mult * w := s.phase.tape.rank hw
    have e : rk X = w * C.rank - rk X.ofDual := by
      have m : len _ (S.ET C w).gen = (S.t.T w).rank * C.rank := R.rank_tensor ..
      exact (rk_dual X.ofDual).trans (by rw [m, t, s.mult, one_mul])
    rw [e, sub_sub_cancel, ht, ← EReal.sub_nonpos, sub_eq_add_neg, neg_neg, add_comm]
    exact h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
