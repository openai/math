/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Route.Link
public import OAI.NumberTheory.RankCircuits.Pool.Volume
public import OAI.NumberTheory.RankCircuits.Flags.Pi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (q : Sweep k I)
abbrev pool (i j) := z.pool (q.s j) (q.s i)
abbrev poolH (i j) : CutMap (z.X (q.s i)) (q.pool i j) := z.poolHigh _ _
abbrev poolL (i j) : CutMap (z.X (q.s j)) (q.pool i j) := z.poolLow _ _

variable [Soundness] {q}

namespace Run
variable (u : q.Run) (d : I → q.game.D)

private theorem product {i j : I} {J : NSA.Obj.{0}} [z.G.Small J] (X : J → z.H.Obj)
    (R : ∀ b, CutMap (z.X (q.s i)) (X b))
    (T : ∀ b, CutMap (z.X (q.s j)) (X b))
    (f : CutMap (z.X (q.s i)) (Obj.pi X)) (g : CutMap (z.X (q.s j)) (Obj.pi X))
    (e : ∀ U, f U = Sub.pi fun b => R b U)
    (e' : ∀ U, g U = Sub.pi fun b => T b U)
    (lx : Legal X := by legal) (lf : Legal R := by legal) (lg : Legal T := by legal) :
    u.signal d f g = Scale.sum (fun b => u.signal d (R b) (T b)) := by
  unfold signal
  focus_sum +swap
  intro h
  unfold ping pulse
  have p (A) : f.map A = Flag.pi (fun b => (R b).map A) := Obj.Flag.ext fun t => e (A.cut t)
  have o (A) : g.map A = Flag.pi (fun b => (T b).map A) := Obj.Flag.ext fun t => e' (A.cut t)
  rw [p,p,o,Flag.over_pi,Flag.over_pi]
  focus_sum
  exact fun _ => rfl

variable [Tight] (pd : u.Paid) {i j : I}
include pd

theorem signal_down (l : q.Link i j) :
    (q.α j * u.signal d (q.poolH i j) (q.poolL i j)).val ≤ₐ[k.g.v] u.down i j := by
  let J := z.hitIdx (q.s j) (q.s i)
  have : k.g.Small J := k.g.light_small (q.links i j)
  rw [product u d _ (fun b : J => z.poolHighCut (z.mem_hits_ival b))
    (fun b : J => z.poolLowCut (z.mem_hits_ival b)) _ _ (fun _ => rfl) (fun _ => rfl)]
  unfold down links
  rw [← z.sum_hitIdx _ _ _ (by legal)]
  vfocus_sum
  intro b
  have a := l.arc (z.mem_hits_ival b)
  exact u.signal_tab d a.high a.low pd l.apart a.sync.symm

theorem signal_up (l : q.Link i j) :
    (q.α i * u.signal d (q.poolL i j) (q.poolH i j)).val ≤ₐ[k.g.v] u.up i j := by
  let J := z.hitIdx (q.s j) (q.s i)
  have : k.g.Small J := k.g.light_small (q.links i j)
  rw [product u d _ (fun b : J => z.poolLowCut (z.mem_hits_ival b))
    (fun b : J => z.poolHighCut (z.mem_hits_ival b)) _ _ (fun _ => rfl) (fun _ => rfl)]
  unfold up links
  rw [← z.sum_hitIdx _ _ _ (by legal)]
  vfocus_sum
  intro b
  have a := l.arc (z.mem_hits_ival b)
  exact u.signal_tab d a.low a.high pd l.apart.symm a.sync

end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
