module

public import OAI.NumberTheory.Langlands.ShadowLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.SpotTrace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI

/-!
# Compact scores and their watch
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt

open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable [SecondCountableTopology T.K]
variable (x : L.CompactPt) {X Y : B.R.NG}

theorem wire_depth (f : Mor X Y) :
    L.wires.score.depth x.pt f =
    x.eval.depth (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f) := by
  change L.arrowDepth _ _ = _
  rw [arrowDepth,dite_eq_left x.compact]
  rfl

theorem wire_q (f : Mor X Y) (t) :
    L.wires.score.q x.pt t f =
    x.eval.q (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f) t := by
  change L.arrowQ _ _ _ = _
  rw [arrowQ,dite_eq_left x.compact]
  rfl

theorem eval_strict [Spot B.R] {f : Mor X Y} (hf : L.wires.score.StrictAt x.pt f) :
    x.eval.Strict (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f) :=
  (Spot.spot x.eval).strict_iff.mpr ((x.wire_depth f) ▸ hf.ok)

theorem strictAt_trace [Spot B.R] {f : Mor X Y} (hf : L.wires.score.StrictAt x.pt f) (t) :
    (B.R.ofNG X).StrictAt (B.R.ofNG Y) (x.eval.atTrace t) (B.R.ng.map f) :=
  (x.eval_strict hf).strictAt_trace t

theorem obsRank_trace [TraceKit B.R] (f : Mor X Y) {t} (ht : 0 ≤ t) :
    (B.R.ofNG X).obsRank (B.R.ofNG Y) (x.eval.atTrace t) (B.R.ng.map f)
      = t * L.wires.score.q x.pt t f := by
  rw [x.eval.obsRank_trace _ _ _ ht,x.wire_q]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt
