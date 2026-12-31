module

public import OAI.NumberTheory.Langlands.WindowDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TraceReading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DepthTest.Readings
import OAI.NumberTheory.Langlands.AFExact

/-!
# Compact depth by readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


namespace CompactPt

variable {L} (x : L.CompactPt)

theorem trace_reading [TraceReading B.R] (t) :
    IsReading (fun X => x.trace X t) :=
  (x.eval.trace_reading t).precomp (L.horiz false).realize.exactC.rightExact

variable [TraceKit B.R]

theorem trace_iso {X Y} (e : IsoA X Y) (t) :
    x.trace X t = x.trace Y t :=
  x.eval.trace_iso (((L.horiz false).realize.c.map_isIso e.hom_isIso).iso) _

theorem trace_bundle (A : L.H.Bundle) (t) :
    x.trace A.obj t = A.rank * max t 0 := by
  let i := (L.horiz false).realize
  exact (x.eval.trace_bundle (i.bundle A) t).trans (congrArg (· * max t 0) (i.rank_eq A.gen))

theorem trace_tensor (A : L.H.Bundle) (X t) :
    x.trace (A.obj ⊗ₒ X) t = A.rank * x.trace X t := by
  let i := (L.horiz false).realize
  rw [trace, x.eval.trace_iso (i.tc.mul A.obj X).symm]
  exact (x.eval.trace_tensor_bundle (i.bundle A) _ t).trans
    (congrArg (· * x.trace X t) (i.rank_eq A.gen))

theorem trace_spectator (t) : Spectator (fun X => x.trace X t) := by
  intro X Y _
  exact (x.trace_iso (tBraid ..) t).trans ((x.trace_tensor (Bundle.of Y) X t).trans (mul_comm ..))

theorem trace_le_of_epic {X Y} {f : Mor X Y} (hf : f.Epic) (t) :
    x.trace Y t ≤ x.trace X t :=
  x.eval.trace_le_of_epic ((L.horiz false).realize.exactC.map_epic hf) _

theorem trace_short {X Y Z} {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) (t) :
    x.trace Y t ≤ x.trace X t + x.trace Z t :=
  x.eval.trace_short ((L.horiz false).realize.exactC h) _

variable [TraceReading B.R] [Spot B.R]

theorem test_readings : x.test.Readings (fun t X => x.trace X t) where
  read := x.trace_reading
  spectator := x.trace_spectator
  lower u r := (x.test_lower u r).trans sub_eq_zero.symm
  upper u {_} hr := by rw [x.test_upper u hr, done_iff_trace]

theorem test_spectator : x.test.Spectator :=
  x.test_readings.depthSpectator

end CompactPt

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
