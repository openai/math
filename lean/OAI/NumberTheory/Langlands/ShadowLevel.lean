module

public import OAI.NumberTheory.Langlands.ShadowBase
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Induced
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Ground
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compact
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointTan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Spot

/-!
# Wires and scores at a level

Canonical data. While defined for any tower level, the laws require
appropriate hypotheses (valid base, valid tower).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

def _root_.OAI.NumberTheory.Langlands.Base.arrowHeight (B : Base) [B.R.NeutralTensor]
    {X Y : B.R.NG} (f : Mor X Y) : ℝ :=
  -B.R.deg ((B.R.ofNG X).domain (B.R.ofNG Y) f).obj

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level) {X Y : B.R.NG}

def arrowTr (z : L.Z) (f : Mor X Y) : Mor X Y :=
  L.liftArrow ((L.D.translate false z).arrow (L.downArrow f))

def arrowTan (x : L.Pt) (f : Mor X Y) : Mor X Y :=
  L.liftArrow ((L.wire X).map (L.wire Y)
    (x.toPoint.tan (L.wire X) (L.wire Y) (L.downArrow f)))

open Classical in
def arrowQ (x : L.Pt) (t : ℝ) (f : Mor X Y) : ℝ :=
  if h : IsCompact (MulAction.orbit L.Z x) then
    (CompactPt.mk x h).eval.q (B.R.ofNG X) (B.R.ofNG Y) f t
  else (L.wire X).obsRank (L.wire Y) x (L.downArrow f)

open Classical in
def arrowDepth (x : L.Pt) (f : Mor X Y) : EReal :=
  if h : IsCompact (MulAction.orbit L.Z x) then
    (CompactPt.mk x h).eval.depth (B.R.ofNG X) (B.R.ofNG Y) f
  else if (L.wire X).StrictAt (L.wire Y) x (L.downArrow f)
    then if L.arrowTan x f = 0 then ⊤ else 0
    else ⊥

variable [SecondCountableTopology T.K]

/-- Neutral wires with horizontal rationality and scores. -/
@[implicit_reducible]
def wires : Wires L.arena B.k where
  C := B.R.NG
  scalar := B.R.scalarNG
  score := {
    rat := L.WireRat
    rank := B.R.rkNG
    height := B.arrowHeight
    tr := L.arrowTr
    q := L.arrowQ
    depth := L.arrowDepth
    tan := L.arrowTan }

/-- Frame (independent of level). -/
@[implicit_reducible] def frame : L.wires.Frame B.model where
  put := B.put

/-- Induced scores on the cylinder ring. -/
def score : Scores L.arena B.model.R := L.frame.induced

end Tower.Level
end OAI.NumberTheory.Langlands.FundamentalCurve
