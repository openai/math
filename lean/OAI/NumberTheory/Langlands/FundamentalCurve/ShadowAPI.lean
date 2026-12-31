module

public import OAI.NumberTheory.Langlands.ShadowLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-!
# Core laws of horizontal scores

`[HaveLevelScores]` gives the wire and play laws, `L.frame_good`,
and bridges such as `L.strict_liftArrow f`.

Further existence/strengthenings separately.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]

class CoreScores (L : T.Level) : Prop where
  laws : L.wires.Laws
  play : Scores.Play B.model L.score
  frame_good : L.frame.Good L.score
  clear_iff_integral {X Y : B.R.NG} (f : Mor X Y) :
    L.wires.score.Clear f ↔
      (B.R.ofNG X).Integral (B.R.ofNG Y) (B.R.ng.map f)
  clear_liftArrow {X Y : B.R.NG} (f : Mor (L.wire X).gen (L.wire Y).gen) :
    L.wires.score.Clear (L.liftArrow f) ↔ (L.wire X).Integral (L.wire Y) f
  strictAt_liftArrow {X Y : B.R.NG} (f : Mor (L.wire X).gen (L.wire Y).gen) (x : L.Pt) :
    L.wires.score.StrictAt x (L.liftArrow f) ↔ (L.wire X).StrictAt (L.wire Y) x f
  strict_liftArrow {X Y : B.R.NG} (f : Mor (L.wire X).gen (L.wire Y).gen) :
    L.wires.score.Strict (L.liftArrow f) ↔ (L.wire X).Strict (L.wire Y) f
  q0_liftArrow {X Y : B.R.NG} {f : Mor (L.wire X).gen (L.wire Y).gen}
      (hf : (L.wire X).Rat (L.wire Y) f) (x : L.Pt) :
    L.wires.score.q x 0 (L.liftArrow f) = (L.wire X).obsRank (L.wire Y) x f
  q_eval {X Y : B.R.NG} {f : Mor X Y} (hf : L.wires.score.rat f)
      (x : L.CompactPt) (e : (B.compact x.label).Eval) (he : L.tangent e = x.point) (t : ℝ) :
    L.wires.score.q x.pt t f = e.q (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f) t
  depth_eval {X Y : B.R.NG} {f : Mor X Y} (hf : L.wires.score.rat f)
      (x : L.CompactPt) (e : (B.compact x.label).Eval) (he : L.tangent e = x.point) :
    L.wires.score.depth x.pt f = e.depth (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f)

attribute [instance] CoreScores.laws CoreScores.play

export CoreScores (frame_good clear_iff_integral clear_liftArrow strictAt_liftArrow
  strict_liftArrow q0_liftArrow q_eval depth_eval)

end Tower.Level

class HaveLevelScores : Prop where
  scores {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.CoreScores

attribute [instance] HaveLevelScores.scores
