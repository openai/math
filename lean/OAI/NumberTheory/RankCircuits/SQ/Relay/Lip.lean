/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Relay.Deep
public import OAI.NumberTheory.RankCircuits.SQ.Meter.Kinetic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}
variable [Soundness]

variable (u : q.Run)


variable (d : I → q.game.D) {m : Scale} {i j : I}
variable (l : q.DeepLink m i j)
include l

omit [Soundness] in
private theorem low_nd (A B : q.Card j) :
    ((q.poolL i j).map A).nd ((q.poolL i j).map B) ≤ 2 * A.nd B := by
  have dx : z.depthRatio (q.s j) (q.s i) ≤ 4 := by
    have e : z.depthRatio (q.s j) (q.s i) - 1 ≼ q.tolerance i j :=
      l.link.cross.depthRatio_err
    xrtrop +cash only [e,l.link.tolerance_ok]
  have n := l.link.cross.low_dilation.nd_sq A B
  change ((q.poolL i j).map A).nd ((q.poolL i j).map B) ^ 2 ≤ _ at n
  cash only [dx,n]

/-- X matches Y in the pool; low target approximates Y. -/
structure Tether (m : Scale) (i j : I) (X : q.Card i) (Y : q.Card j) (e : ℝˢ) : Prop where
  high : q.Affordable m i X
  low : Y.Fits m
  aligned : m.Tiny (((q.poolL i j).map Y).nd₁ ((q.poolH i j).map X)).val
  gap : ((u.target j).nd Y).val ≤ₐ[m.v] e
  size : m.Mod e

variable {u} {X : q.Card i} {Y : q.Card j} {e : ℝˢ} (h : u.Tether m i j X Y e)
include h

private theorem match_gap :
    (((q.poolL i j).map (u.target j)).nd ((q.poolH i j).map X)).val ≤ₐ[m.v] 2 * e := by
  have t := (((h.low.map _).tiny_nd_iff (h.high.fits.map _))).mpr h.aligned
  xrtrop +cash only [t,h.gap,low_nd l (u.target j) Y,
    (((q.poolL i j).map (u.target j)).nd_triangle ((q.poolL i j).map Y) ((q.poolH i j).map X))]

variable (b : m.Mod (q.radius i)) (T : q.Affordable m i (u.target i))
  (C : q.Affordable m i (u.reply i (d i)))
include b T C

/-- The star polarization controls ordinary polarization up to
an error linear in the approximation gap and in the radius. -/
theorem pendulum_bound :
    (((u.reply i (d i)).nd X).val ^ 2 - ((u.target i).nd X).val ^ 2) / 2 ≤ₐ[m.v]
      (u.pendulum (q.poolH i j) (q.poolL i j) d).val + q.radius i * (2*e) := by
  let f := q.poolH i j
  let g := q.poolL i j
  have cs := Flag.nd_square_diff_val (f.map (u.reply i (d i))) (f.map (u.target i))
    (f.map X) (g.map (u.target j))
  rw [Flag.nd_comm (f.map X)] at cs
  have step : ((f.map (u.reply i (d i))).nd (f.map (u.target i))).val ≤ₐ[m.v] q.radius i := by
    have a := ((u.reply_nudged i (d i)).map f).nd_step (q.circle i).nonneg (q.circle i).hi
    xrtrop only [a,b,l.le]
  unfold pendulum
  xrtrop +cash +zetaDelta only [cs,step,match_gap l h,b,h.size,
    l.square C h.high,l.square T h.high]

theorem prize_polar :
    (((u.reply i (d i)).nd X).val ^ 2 - ((u.target i).nd X).val ^ 2) / 2 ≤ₐ[m.v]
      (u.highPrize d i j).val + q.radius i * (2*e) := by
  unfold highPrize prize
  xrtrop +cash only [pendulum_bound d l h b T C,q.r_ok i]

theorem prize_anchor :
    0 ≤ₐ[m.v] (u.highPrize d i j).val + q.radius i * (2*e) +
       q.radius i * ((u.answer i (d i)).nd X).val := by
  -- use q.r actual, whose .val equals radius through z.G;
  -- no m-fit on Sweep answer assumed.
  have step :
      ((u.reply i (d i)).nd (u.target i)).val *
        ((u.answer i (d i)).nd X).val ≤ₐ[m.v]
      q.radius i * ((u.answer i (d i)).nd X).val := by
    have n : (u.reply i (d i)).nd (u.target i) ≤ q.r i :=
      (q.circle i).step (u.target i) _
    xrtrop +cash only [n,q.r_ok i,l.le]
  have s :
      ((u.reply i (d i)).nd (u.answer i (d i)) ^ 2 -
       (u.target i).nd (u.answer i (d i)) ^ 2 +
       (u.reply i (d i)).nd (u.target i) ^ 2)/2 +
       q.r i * (u.answer i (d i)).nd₁ (u.reply i (d i)) = 0 :=
    (q.circle i).scatter ..
  unfold highPrize prize
  xrtrop +cash only [step,s,pendulum_bound d l h b T C,
    Flag.nd_square_diff_val (u.reply i (d i)) (u.target i) (u.answer i (d i)) X]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run
