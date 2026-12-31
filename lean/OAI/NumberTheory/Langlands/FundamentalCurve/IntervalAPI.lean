module

public import OAI.NumberTheory.Langlands.PointInterval
import OAI.NumberTheory.Langlands.SegmentSat

/-! Closure module for `IntervalAPI`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem IntervalAPI.proved : IntervalAPI := by
  refine ⟨?_⟩
  rintro R A B ⟨q,h⟩
  have hr : A.Rational q.hi := A.d_ne_bot.mp (by simpa only [Bundle.d_form] using h.hi)
  have hep : hr.subbundle.form.Segment B.form (.epi q.proj q.proj_epic) := by
    apply hr.segment_incl.seq_iff.mp
    rw [Sq.mono_seq_epi, q.span_proj]
    exact h
  obtain ⟨p,_,hp⟩ := (Bundle.segment_epi_iff ..).mp hep
  obtain ⟨i,g,_,_,he⟩ := hr.ses
  exact ⟨_,_,inferInstance,inferInstance,i,g,p,he,hp⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
