module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.SpotTrace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.Walk.Climb

/-!
# Raw rank path and right layers for the depth calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
open ArithmeticIntersections Arith Set Filter
open scoped Topology

variable {R : Arith} {v : Place R} (e : v.Eval) (A B : R.Bundle) (f : Mor A.gen B.gen)

def raw (t : ℝ) := e.trace B.obj t - e.trace (A.im B f).quot t
def layer (t : ℝ) := e.slope B.obj t - e.slope (A.im B f).quot t

theorem q_pos {t} (h : 0 < t) :
    e.q A B f t = raw e A B f t / t := ite_eq_left h

theorem q_nonpos {t} (h : t ≤ 0) :
    e.q A B f t = layer e A B f 0 := ite_eq_right h.not_gt

variable [SlopeKit R]

theorem raw_zero : raw e A B f 0 = 0 := by
  simp [raw,TraceKit.trace_of_nonpos _ _ le_rfl]

theorem raw_eq {t} (ht : 0 ≤ t) : raw e A B f t = t * e.q A B f t :=
  e.obsRank_trace A B f ht

def path : Walk where
  val := raw e A B f
  rate := layer e A B f
  zero := raw_zero ..
  cont := (SlopeKit.continuous_trace_time ..).sub (SlopeKit.continuous_trace_time ..)
  deriv h := (SlopeKit.hasDeriv_trace _ _ h).sub (SlopeKit.hasDeriv_trace _ _ h)


theorem rising : (path e A B f).Rising := by
  intro x _ y _ h
  change layer .. ≤ layer ..
  rw [layer,layer,SlopeKit.slope_bundle,SlopeKit.slope_bundle]
  exact sub_le_sub le_rfl (SlopeKit.slope_anti _ _ h)

theorem q_nonneg (t) : 0 ≤ e.q A B f t := by
  rcases le_or_gt t 0 with h|h
  · rw [q_nonpos _ _ _ _ h]
    exact sub_nonneg.mpr (SlopeKit.slope_le_of_epic _ (A.im B f).proj_epic _)
  · rw [q_pos _ _ _ _ h]
    exact div_nonneg
      (sub_nonneg.mpr (TraceKit.trace_le_of_epic _ (A.im B f).proj_epic _)) h.le

theorem q_mono : Monotone (e.q A B f) := by
  intro s t h
  rcases le_or_gt t 0 with ht|ht
  · rw [q_nonpos _ _ _ _ ht,q_nonpos _ _ _ _ (h.trans ht)]
  rw [q_pos _ _ _ _ ht]
  rcases le_or_gt s 0 with hs|hs
  · rw [q_nonpos _ _ _ _ hs]
    exact Walk.rate_zero_le _ (rising e A B f) ht
  · rw [q_pos _ _ _ _ hs]
    exact Walk.avg_mono _ (rising e A B f) hs h

theorem q_continuous : Continuous (e.q A B f) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with h|rfl|h
  · exact (continuousWithinAt_const.congr
      (fun _ (hx : _ ∈ Iio 0) => q_nonpos _ _ _ _ (mem_Iio.mp hx).le)
      (q_nonpos _ _ _ _ h.le)).continuousAt (Iio_mem_nhds h)

  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · exact continuousWithinAt_const.congr
        (fun _ hx => q_nonpos _ _ _ _ (mem_Iio.mp hx).le)
        (q_nonpos _ _ _ _ le_rfl)
    · unfold ContinuousWithinAt
      rw [q_nonpos _ _ _ _ le_rfl]
      apply ((SlopeKit.tendsto_trace_div e B.obj).sub
        (SlopeKit.tendsto_trace_div e (A.im B f).quot)).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [q_pos _ _ _ _ (mem_Ioi.mp hs),raw,sub_div]
  · refine ((((path e A B f).cont.continuousAt.div continuousAt_id h.ne'
      ).continuousWithinAt.congr (fun _ hx => q_pos _ _ _ _ (mem_Ioi.mp hx))
        (q_pos _ _ _ _ h))).continuousAt (Ioi_mem_nhds h)

theorem q_product (C D U V : R.Bundle) (g : Mor C.gen D.gen) (j : Mor U.gen V.gen)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      layer e A B f x * layer e C D g y ≤ layer e U V j (x+y))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    e.q A B f s * e.q C D g t ≤ e.q U V j (s+t) := by
  rw [q_pos _ _ _ _ hs, q_pos _ _ _ _ ht, q_pos _ _ _ _ (add_pos hs ht)]
  exact Walk.avg_mul _ _ (path e U V j) (rising ..) (rising ..) h hs ht

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
