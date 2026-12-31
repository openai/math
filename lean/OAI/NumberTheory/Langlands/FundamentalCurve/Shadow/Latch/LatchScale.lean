module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchMeters
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial.DialSpeed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds

/-!
# Reading band bounds
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

open Dial Tower.Level

variable {L : T.Level} [SlopeKit B.R] (x : L.CompactPt)
variable {D : L.H.C}

theorem low {s m : ℝ} (hs : 0 ≤ s) (hm : x.slope D 0 ≤ m) :
    (∀ t : ℝ, 0 ≤ t → t < s → x.slope D t = m) ↔ x.trace D s = m * s := by
  refine ⟨fun h => ?_, fun h _ => x.eval.slope_eq_of_trace hm h⟩
  rw [CompactPt.trace,← x.eval.integral_slope, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  change ∫ t in Set.Ioo 0 s, x.slope D t = _
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      (show Set.EqOn (x.slope D) (fun _ => m) (Set.Ioo 0 s) from
        fun _ ht => h _ ht.1.le ht.2)]
  simp [hs,mul_comm]

theorem low_speed {s m : ℝ} (hs : 0 < s) (hm : x.slope D 0 ≤ m) :
    (∀ t : ℝ, 0 ≤ t → t < s → x.slope D t = m) ↔ speed x.pt s D = m := by
  rw [speed_compact _ hs, div_eq_iff hs.ne', low x hs.le hm]

theorem high_speed [L.CompactLaws] {s : ℝ} (hs : 0 ≤ s) :
    (∀ t, 0 ≤ t → s ≤ t → x.slope D t = 0) ↔ Flat (fun t => speed x.pt t D) s := by
  simp only [← speed_rate x (tangent_eval x), ← done_flat _ _ hs, SlopeKit.done_iff]
  exact ⟨fun h => h _ hs le_rfl, fun h _ _ le =>
    le_antisymm ((anti x D le).trans_eq h) (x.eval.slope_nonneg ..)⟩

theorem same_slope {E : L.H.C}
    (h : ∀ t, speed x.pt t D = speed x.pt t E) (t) :
    x.slope D t = x.slope E t := by
  have e : x.trace D = x.trace E := by
    funext u
    rcases lt_or_ge 0 u with hu|hu
    · specialize h u
      rwa [speed_compact _ hu, speed_compact _ hu, div_left_inj' hu.ne'] at h
    · exact (x.eval.trace_of_nonpos _ hu).trans (x.eval.trace_of_nonpos _ hu).symm
  rw [CompactPt.slope,CompactPt.slope,Place.Eval.slope,Place.Eval.slope]
  congr 1

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

