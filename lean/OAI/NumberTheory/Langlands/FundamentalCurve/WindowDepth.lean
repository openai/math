module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Spot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Depth and window ranks at a compact-place point

For all horizontal bundles (not just wires).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Tower.Level

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

namespace CompactPt

variable {L : T.Level} (x : L.CompactPt)
variable (A D : L.H.Bundle) (f : Mor A.gen D.gen)

def depth : EReal :=
  x.eval.depth ((L.horiz false).realize.bundle A)
    ((L.horiz false).realize.bundle D) ((L.horiz false).realize.g.map f)

def q : ℝ → ℝ :=
  x.eval.q ((L.horiz false).realize.bundle A)
    ((L.horiz false).realize.bundle D) ((L.horiz false).realize.g.map f)

end CompactPt

class WindowDepth (L : T.Level) : Prop where
  strictAt_iff (x : L.CompactPt) {A D : L.H.Bundle} (f : Mor A.gen D.gen) :
    A.StrictAt D x.point f ↔ 0 ≤ x.depth A D f
  pole (x : L.CompactPt) {A D : L.H.Bundle} {f} (h : A.Rat D f) {t : ℝ} (ht : 0 ≤ t) :
    -↑t ≤ x.depth A D f ↔ x.Done (A.domain D f).quot t
  q_pos (x : L.CompactPt) {A D : L.H.Bundle} {f} (h : A.Rat D f) {t : ℝ} (ht : 0 < t) :
    x.q A D f t = (x.trace D.obj t - x.trace (A.im D f).quot t) / t
  q_zero (x : L.CompactPt) {A D : L.H.Bundle} {f} (h : A.Rat D f) :
    x.q A D f 0 = A.obsRank D x.point f
  continuous_q {A D : L.H.Bundle} {f} (h : A.Rat D f) :
    Continuous fun p : L.CompactPt × ℝ => p.1.q A D f p.2
  depth_of (x : L.CompactPt) (v) (e : (B.compact v).Eval) (he : L.tangent e = x.point)
      (A D f) :
    x.depth A D f = e.depth ((L.horiz false).realize.bundle A)
      ((L.horiz false).realize.bundle D) ((L.horiz false).realize.g.map f)
  q_of (x : L.CompactPt) (v) (e : (B.compact v).Eval) (he : L.tangent e = x.point)
      {A D : L.H.Bundle} {f} (h : A.Rat D f) :
    x.q A D f = e.q ((L.horiz false).realize.bundle A)
      ((L.horiz false).realize.bundle D) ((L.horiz false).realize.g.map f)
  depth_translate (x : L.CompactPt) (z : L.Z) {A D : L.H.Bundle} {f} (h : A.Rat D f) :
    x.depth ((L.D.translate false z).bundle A)
      ((L.D.translate false z).bundle D) ((L.D.translate false z).g.map f) =
        ↑(TimeGroup.scale z) * (z • x).depth A D f
  q_translate (x : L.CompactPt) (z : L.Z) {A D : L.H.Bundle} {f} (h : A.Rat D f) (t : ℝ) :
    x.q ((L.D.translate false z).bundle A)
      ((L.D.translate false z).bundle D) ((L.D.translate false z).g.map f)
      (TimeGroup.scale z * t) = (z • x).q A D f t

namespace CompactPt
export WindowDepth (strictAt_iff pole q_pos q_zero depth_of q_of depth_translate q_translate)
end CompactPt

export WindowDepth (continuous_q)

end Tower.Level

class HaveWindowDepth : Prop where
  window {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    (L : T.Level) : L.WindowDepth

attribute [instance] HaveWindowDepth.window
