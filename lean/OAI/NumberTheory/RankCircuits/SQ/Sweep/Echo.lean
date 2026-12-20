/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Run
public import OAI.NumberTheory.RankCircuits.SQ.Tight

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}
variable [Soundness]

variable (u : q.Run)

open Rail

theorem fits : u.Z.Fits k.f := ⟨q.stop,by xtrop only [q.stop_ok],u.box⟩

theorem regular (t) : k.Regular q.cap (u.Z.cut t) :=
  q.regular (u.win_at t)

private theorem first (p : u.Paid) (t) :
    ∃ b : z.G.R, k.f.Mod b ∧ q.κ * k.debt (u.Z.cut t) + b ≤ u.bill t :=
  q.speeds.floor (u.x.slide p _).lo (q.tilt_f _) _ _ _ _

section
variable [Tight]

private theorem lower (p : u.Paid) (t) : k.f.Mod (min 0 (u.bill t)).val := by
  obtain ⟨b,m,h⟩ := u.first p t
  xrtrop only [m,h,q.κ_ok,debt_nonneg (u.regular t).fixed]

theorem bill_mod (p : u.Paid) {t} (h : In q.A t) : k.f.Mod (u.bill t) := by
  let s := q.tape
  let f i := u.bill (s.grid.right i)
  have eq {t} (h : In q.A t) : u.bill t = f (s.slot t) := by
    unfold f bill time
    rw [u.pick.snap_cell (s.has h),u.pick.snap_cell (s.grid.has_right _),
      u.grid.cell (s.has h)]
  have sum : s.area u.bill = s.area (fun t => f (s.slot t)) := by
    unfold area
    apply reval_congr
    · legal
    · legal
    exact fun _ h => eq (s.in_supp h)
  rw [eq h]
  exact s.slot_afford (by xtrop only [q.span_ok]) q.fine.2.2 f
    (by rw [← sum]; exact u.allowance p) q.game.budget_mod (fun _ => u.lower p _) _

/-- The resulting global model is clean on every cut. -/
theorem clean (p : u.Paid) : k.CleanFlag q.cap u.Z := by
  refine ⟨u.fits,fun t => ⟨u.regular t,?_⟩⟩
  by_cases h : t ≤ -q.stop
  · rw [u.box.low h,debt_top]; xrtrop
  by_cases e : q.stop < t
  · rw [u.box.high e,debt_bot]; xrtrop
  obtain ⟨b,m,g⟩ := u.first p t
  have inside : In q.A t := by xtrop only [q.room,h,e]
  xrtrop only [m,g,q.κ_ok,debt_nonneg (u.regular t).fixed,u.bill_mod p inside]

end

def old (t) := u.x.play (u.time t)
def new (t) := u.x.play (u.time t + q.dt)
def cut (i d t) := q.game.preview (u.old t) (u.new t) (u.Z.cut t) i d

@[legal] theorem legal_old : Legal (old (q := q)) := by unfold old; legal
@[legal] theorem legal_new : Legal (new (q := q)) := by unfold new; legal
@[legal] theorem legal_cut : Legal (cut (q := q)) := by unfold cut; legal

private theorem lo {t} (h : t ≤ -q.stop) (i d) : u.cut i d t = ⊤ := by
  rw [cut,u.box.low h,Game.preview_top]

private theorem hi {t} (h : q.stop < t) (i d) : u.cut i d t = ⊥ := by
  rw [cut,u.box.high h,Game.preview_bot]

theorem grain (i d) : Grained (u.cut i d) q.tape.grid :=
  q.tape.grained _
    (fun _ _ h => q.game.preview_mono (u.x.play_anti (u.time_mono h))
      (u.x.play_anti (by gcongr; exact u.time_mono h)) (u.Z.antitone h) i d)
    (fun _ h => u.lo (by cash only [q.room,h]) i d)
    (fun _ h => u.hi (by cash only [q.room,h]) i d)
    (by
      intro j t v a b
      unfold cut old new time
      rw [u.pick.snap_cell a,u.pick.snap_cell b,u.grid.cell a,u.grid.cell b])

/-- The response to a card, with free draw. -/
def answer (i) (d : q.game.D) : q.Card i := Flag.make _ _ (u.grain i d)

@[legal] theorem legal_answer : Legal (answer (q := q)) := by unfold answer; legal

theorem answer_grid (i d) : (u.answer i d).On q.tape.grid := u.grain i d

theorem answer_box (i d) : (u.answer i d).box q.stop :=
  ⟨fun h => u.lo h i d,fun h => u.hi h i d⟩

theorem answer_fits (i d) : (u.answer i d).Fits k.f :=
  ⟨q.stop,by xtrop only [q.stop_ok],u.answer_box i d⟩

theorem portrait [Tight] (p : u.Paid) (i d) :
    k.Portrait (q.s i) u.Z (u.answer i d) :=
  ⟨u.fits,u.answer_fits i d,fun t => q.game.preview_depicts _ _ (u.x.tune p _) (u.x.tune p _)
    ((u.clean p).cut t) i d⟩

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run
