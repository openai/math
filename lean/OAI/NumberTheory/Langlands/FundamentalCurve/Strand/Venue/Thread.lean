module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Funded
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Vary

/-! Trace of gauge. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}



variable [SlopeTensor B.R] (D : Venue L) (f g : Gauge L.H)
    (x : L.Pt) {s t : ℝ}

omit [SlopeTensor B.R] in
lemma trace_nonneg (X s) : 0 ≤ D.trace x X s := (D.eye x).trace_nonneg ..
lemma trace_mono (X) : Monotone (D.trace x X) := (D.eye x).trace_mono _

lemma trace_iso {X Y} (i : IsoA X Y) (t) : D.trace x X t = D.trace x Y t :=
  (D.eye x).trace_iso ((realizer L).c.iso i) t

lemma trace_tensor (A : L.H.Bundle) (X t) :
    D.trace x (A.obj ⊗ₒ X) t = A.rank * D.trace x X t := by
  rw [D.trace_iso x (tBraid _ _)]
  exact Gauge.eval_trace_tensor_bundle (i := (realizer L).toTMap) (realizer L).rank_eq ..

lemma slope_quot (t) : D.slope x f.U.quot t ≤ f.B.rank :=
  (curtain L).gauge_slope_le _ _ _

omit [SlopeTensor B.R] in
lemma thread_nonneg (t) : 0 ≤ D.thread f x t :=
  div_nonneg (D.trace_nonneg ..) f.pos.le
lemma thread_mono : Monotone (D.thread f x) :=
  fun _ _ h => div_le_div_of_nonneg_right (D.trace_mono _ _ h) f.pos.le

lemma thread_zero : D.thread f x 0 = 0 := by
  rw [thread,trace,(D.eye x).trace_of_nonpos _ le_rfl,zero_div]

lemma thread_lip (hs : 0 ≤ s) (hst : s ≤ t) :
    D.thread f x t - D.thread f x s ≤ t - s := by
  rw [thread,thread,← sub_div,div_le_iff₀' f.pos]
  exact ((D.eye x).trace_sub_bounds _ hs hst).2.trans
    (mul_le_mul_of_nonneg_right (D.slope_quot ..) (sub_nonneg.mpr hst))

lemma thread_le (ht : 0 ≤ t) : D.thread f x t ≤ t := by
  simpa [thread_zero] using D.thread_lip f x le_rfl ht

lemma thread_product (hs : 0 ≤ s) (ht : 0 ≤ t) :
    D.thread f x s + D.thread g x t ≤ D.thread (f.product g) x (s+t) := by
  obtain ⟨_,_,k⟩ := f.product_short g
  have h : D.trace x (f.source.obj ⊗ₒ g.U.quot) t + D.trace x (g.B.obj ⊗ₒ f.U.quot) s ≤
      D.trace x (f.product g).U.quot (t+s) :=
    (D.eye x).trace_short_add ((realizer L).exactC k) ht hs
  rw [D.trace_tensor,D.trace_tensor,f.rank_source] at h
  unfold thread
  rw [add_comm s t,(f.rank_product g), div_add_div _ _ f.pos.ne' g.pos.ne']
  exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg f.pos.le g.pos.le)

variable {D}

lemma Reads.scale_thread (P : D.Reads) {f g : Gauge L.H} {z : L.Z}
    (h : Gauge.Sent (gust z).c f g) (u : ℝ) :
    D.thread g x (z.scale * u) = z.scale * D.thread f (z • x) u := by
  rw [thread,thread,h.rank, ← D.trace_iso _ h.iso.some]
  rw [show gust z = L.D.translate false z from rfl,P.scale,mul_div_assoc]

lemma Heights.probe_le (P : D.Heights) (hs : 0 ≤ s) (h : s ≤ D.thread f x s) (X) :
    x (f.probe X) ≤ D.slope x X s * f.B.rank := by
  rw [← P.at_zero x]
  exact (curtain L).probe_le ((le_div_iff₀' f.pos).mp h) X hs

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
