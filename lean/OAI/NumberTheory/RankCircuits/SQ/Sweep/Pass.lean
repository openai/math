/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Tape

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
variable [Soundness]

namespace Sheet

variable {q} (x : q.Sheet)

/-- Instantaneous bill and cash balance. -/
def bill (t) := q.speeds.bill (x.play t) (x.play (t+q.dt)) (x.high t) (x.low t) (q.tilt t)
def balance (t) := q.game.net (q.ε*q.speeds.spread) (x.play t) (q.tilt t)

@[legal] theorem legal_bill : Legal (bill (q := q)) := by unfold bill; legal
@[legal] theorem legal_balance : Legal (balance (q := q)) := by unfold balance; legal

def Best (t) := q.game.Win (x.play t) (q.tilt t)

/-- Walking the grid. -/
structure Walk (Z : ℝˢ → k.space.Sub) : Prop where
  down : Antitone Z
  lo {t} : t ≤ -q.stop → Z t = ⊤
  hi {t} : q.stop < t → Z t = ⊥
  win (t) : Mark q.dt t → x.Best t (Z t)

end Sheet

variable {B : NSA.Obj.{0}} [Testable B]

open Rail

theorem walks (x : B → q.Sheet) (l : Legal x := by legal) :
    ∃ Z : B → ℝˢ → k.space.Sub, Legal Z ∧ ∀ b, (x b).Walk (Z b) := by
  let s := q.ticks
  let D := s.grid.cell
  let : k.J.Small D := s.small_cell (by xtrop only [q.span_ok])
    (by xtrop only [q.dt_ok])
  let r := s.grid.right
  obtain ⟨P,p,h⟩ := q.game.path (D := D) (fun i j => r i ≤ r j)
    (fun b i => (x b).play (r i)) (fun i => q.tilt (r i))
    (fun _ _ _ => le_trans)
    (fun b _ _ h => ⟨(x b).play_anti h,q.tilt_anti h⟩)
    (fun i => by xtrop only [q.tilt_mod (r i)])
  let Z b t := if t ≤ -q.stop then ⊤ else if q.stop < t then ⊥ else P b (s.slot t)
  have has {t} (a : ¬ t ≤ -q.stop) (u : ¬ q.stop < t) :=
    s.has (x := t) (by xtrop only [a,u,q.room])
  refine ⟨Z,by legal, fun b => ⟨?_,fun h => ite_eq_left h,fun hi => ?_,?_⟩⟩
  · intro t v le
    unfold Z
    by_cases m : t ≤ -q.stop
    · rw [ite_eq_left m]; exact le_top
    have n : ¬ v ≤ -q.stop := fun e => m (le.trans e)
    rw [ite_eq_right n,ite_eq_right m]
    by_cases e : q.stop < v
    · rw [ite_eq_left e]; exact bot_le
    have d : ¬ q.stop < t := fun f => e (f.trans_le le)
    rw [ite_eq_right e,ite_eq_right d]
    exact (h b).1 _ _ ((has m d).mono (has n e) le)
  · unfold Z; rw [ite_eq_right (by xtrop only [hi,q.stop_ok]),ite_eq_left hi]
  · intro t mt
    unfold Z; split
    · exact (x b).top ‹_›
    split
    · exact (x b).bot ‹_›
    next a u =>
      have e : r (s.slot t) = t :=
        le_antisymm ((s.compare_mark (has a u) mt).mp le_rfl) (has a u).2
      exact Eq.mp (congrArg (fun t' => (x b).Best t' (P b (s.slot t))) e) ((h b).2 _)

variable {q} {x : q.Sheet} {Z : ℝˢ → k.space.Sub}

/-- Summed bill at fine resolution. -/
theorem Sheet.Walk.total (w : x.Walk Z) (paid : x.Paid) (l : Legal Z := by legal) :
    q.ticks.area (fun t => x.bill (q.ticks.snap t) (Z (q.ticks.snap t))) ≤ₐ[k.f.v] q.game.budget := by
  let s := q.ticks
  let v t := x.bill t (Z t)
  let f t := x.balance (t+q.dt) (Z (t+q.dt))
  have le : (q.ε * s.area (fun t => v (s.snap t))).val ≤ₐ[k.T.v]
      (q.ε * (f q.A - f (-q.A))).val := by
    have := s.line_mod k.T (by xtrop only [q.span_ok])
    rw [ε, ← s.difference f]
    vfocus_sum
    intro t
    let y := s.snap t
    have m : Mark q.dt y := ((s.mem _).mp (s.grid.right_mem (s.slot t))).1
    unfold f
    rw [sub_add_cancel]
    exact (x.slide paid y).gain (w.win y m) (q.tilt_f _)
      (q.tilt_step (s.snap_in t)) (q.tilt_f _) (w.win _ (m.add mark_self))
      (w.down (by xtrop only [q.dt_ok]))
  have start : -(f (-q.A)).val ≤ₐ[k.f.v] q.game.budget := by
    unfold f
    rw [w.lo (by xtrop only [q.room,q.dt_ok])]
    exact q.game.initial _ _ (x.start) (by
      rw [Scale.R.val_mul,mul_right_comm]
      xtrop only [q.ε_ok,q.speeds.spread_mod])
  have last : f q.A = 0 := by
    unfold f balance
    rw [w.hi (by xtrop only [q.room,q.dt_ok]), Game.net_bot]
  change s.area (fun t => v (s.snap t)) ≤ₐ[k.f.v] q.game.budget
  xrtrop only [le,start,last,q.ε_ok]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
