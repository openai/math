module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb.PlumbKernel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb.PlumbSpot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb.PlumbFrame
import OAI.NumberTheory.Langlands.BaseBasic

/-! # Column test at tower levels -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb
open scoped Ac
open ArithmeticIntersections.Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) (p : L.CompactPt)
variable {X Y : B.R.NG}

private theorem d (x : Mor X Y) :
    L.wires.score.depth (L.arena.inc p) x = p.eval.depth (B.R.ofNG X) (B.R.ofNG Y) x := by
  change L.arrowDepth p.pt x = _
  rw [Tower.Level.arrowDepth,dite_eq_left p.compact]

private theorem q (x : Mor X Y) (t) :
    L.wires.score.q (L.arena.inc p) t x = p.eval.q (B.R.ofNG X) (B.R.ofNG Y) x t := by
  change L.arrowQ p.pt t x = _
  rw [Tower.Level.arrowQ,dite_eq_left p.compact]

variable [Spot B.R]

private theorem strict_eval {x : Mor X Y} (hx : L.wires.score.StrictAt (L.arena.inc p) x) :
    p.eval.Strict (B.R.ofNG X) (B.R.ofNG Y) x :=
  p.eval.spot.strict_iff.mpr (hx.ok.trans (d L p x).le)

theorem fathom [SlopeKit B.R] [Serre.Available.{0}] [L.CoreScores]
    (h : Transverse.Strong (len B.R.N)) : Fathom L.wires where
  uncover := uncover L h
  detect {_} _ {X Y Z x g a f p t} ht hx e at' hf small := by
    change 0 < B.R.rkNG (aid X) at hx
    rw [B.R.rkNG_aid] at hx
    rw [d]
    simp only [q] at small
    exact detect (B := B.R.ofNG Y) (g := g) (a := a) ht hx e
      (strict_eval L p at'.1) (fun i => strict_eval L p (at'.2.1 i))
      (fun i => strict_eval L p (at'.2.2 i))
      (strict_eval L p hf) small

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

