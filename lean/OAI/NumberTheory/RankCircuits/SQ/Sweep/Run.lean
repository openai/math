/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Pass
public import OAI.NumberTheory.RankCircuits.SQ.Meter.Beat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (q : Sweep k I)
variable [Soundness]

open Rail

/-- The output of the sweep. Includes the original sheet. -/
structure Run where
  x : q.Sheet
  pick : q.tape.grid.Pick
  Z : k.space.Flag
  grid : Z.On q.tape.grid
  box : Z.box q.stop
  win (t) : x.Best (pick.snap t) (Z.cut t)
  total : x.Paid → q.tape.area (fun t => x.bill (pick.snap t) (Z.cut t)) ≤ₐ[k.f.v] q.game.budget

@[implicit_reducible] def runLaw :=
  Law.pull (fun u : q.Run => (u.x,u.pick,u.Z))

attribute [instance] runLaw

namespace Run

instance : AllLegal q.Run := ⟨fun u => legal_all (u.x,u.pick,u.Z)⟩

@[legal] theorem legal_mk : Legal (mk (q := q)) := by
  legal_intro P _x hx _p hp _Z hz _a _ha _b _hb _c _hc _d _hd
  exact ⟨hx,hp,hz⟩

@[legal] theorem legal_x : Legal (x (q := q)) := by
  legal_intro P u h
  change Plot (fun p => ((u p).x,(u p).pick,(u p).Z)) at h
  exact h.1

@[legal] theorem legal_pick : Legal (pick (q := q)) := by
  legal_intro P u h
  change Plot (fun p => ((u p).x,(u p).pick,(u p).Z)) at h
  exact h.2.1

@[legal] theorem legal_Z : Legal (Z (q := q)) := by
  legal_intro P u h
  change Plot (fun p => ((u p).x,(u p).pick,(u p).Z)) at h
  exact h.2.2

variable {q} (u : q.Run)

abbrev Paid := u.x.Paid

def time (t) := u.pick.snap t
def bill (t) := u.x.bill (u.time t) (u.Z.cut t)

@[legal] theorem legal_time : Legal (time (q := q)) := by unfold time; legal
@[legal] theorem legal_bill : Legal (bill (q := q)) := by unfold bill; legal

theorem time_mono : Monotone u.time := q.tape.snap_mono _
theorem time_close (t) : t-q.η ≤ u.time t ∧ u.time t ≤ t+q.η :=
  u.pick.snap_bounds q.tape.fine t
theorem together (t) : Together q.η t (u.time t) := q.tape.pick_together _ _

theorem win_at (t) :
    q.game.Win (u.x.play (u.time t)) (q.tilt (u.time t)) (u.Z.cut t) := u.win t

theorem allowance (h : u.Paid) : q.tape.area u.bill ≤ₐ[k.f.v] q.game.budget := u.total h

end Run

section

variable {B : NSA.Obj.{0}} [Testable B] (x : B → q.Sheet)

private theorem picks (Z : B → ℝˢ → k.space.Sub)
    (w : ∀ b, (x b).Walk (Z b)) (lz : Legal Z) (lx : Legal x) :
    ∃ p : B → q.tape.grid.Pick, Legal p ∧ ∀ b,
      (∀ t, In q.A t → Mark q.dt ((p b).snap t)) ∧
      ((x b).Paid → q.tape.area (fun t =>
        (x b).bill ((p b).snap t) (Z b ((p b).snap t))) ≤ₐ[k.f.v] q.game.budget) := by
  let f b t := (x b).bill (q.ticks.snap t) (Z b (q.ticks.snap t))
  have sub : q.tape.grid ⊆ q.ticks.grid := by
    intro t ht
    have s := (q.tape.mem t).mp ht
    exact (q.ticks.mem t).mpr ⟨q.refines.trans s.1,s.2⟩
  obtain ⟨a,la,m⟩ := Grain.choose_pick (fun _ => q.tape.grid) f
    (fun _ => q.ticks.grid) (fun _ => sub) (fun _ t ht _ => by
      have h := q.ticks.has ((q.tape.inside _).mp ht)
      unfold f Rail.snap
      rw [h.ceil,q.ticks.slot_eq (q.ticks.grid.has_right _)])
  let p b : q.tape.grid.Pick :=
    ⟨fun i => q.ticks.snap ((a b).sample i),by legal,
      fun i => q.ticks.snap_has q.tape q.refines ((a b).has i)⟩
  have eq b t (h : In q.A t) : (p b).snap t = q.ticks.snap ((a b).snap t) := by
    rw [(p b).snap_cell (q.tape.has h),(a b).snap_cell (q.tape.has h)]
  refine ⟨p,by legal, fun b => ⟨fun t h => ?_,fun paid => ?_⟩⟩
  · rw [eq b t h]
    exact ((q.ticks.mem _).mp (q.ticks.grid.right_mem _)).1
  · have h : q.tape.area (fun t => (x b).bill ((p b).snap t) (Z b ((p b).snap t))) ≤
          q.tape.area (f b) := by
      unfold area
      apply reval_mono_on
      · legal
      · legal
      intro t ht; rw [eq _ _ (q.tape.in_supp ht)]
      exact (m b).snap t
    have g : q.tape.area (f b) ≤ₐ[k.f.v] q.game.budget := (w b).total paid
    xrtrop only [h,g]

theorem runs (l : Legal x := by legal) :
    ∃ u : B → q.Run, Legal u ∧ ∀ b, (u b).x = x b := by
  obtain ⟨Z,lz,w⟩ := q.walks x
  obtain ⟨p,lp,g⟩ := picks q x Z w lz l
  let f b t := Z b ((p b).snap t)
  have lo b t (h : t ≤ -q.stop) : f b t = ⊤ :=
    (w b).lo ((q.tape.pick_together _ _ _ q.stop_mark.neg).mp h)
  have hi b t (h : q.stop < t) : f b t = ⊥ :=
    (w b).hi (not_le.mp (fun e =>
      h.not_ge ((q.tape.pick_together _ _ _ q.stop_mark).mpr e)))
  have grid b : Grained (f b) q.tape.grid :=
    q.tape.grained _ ((w b).down.comp_monotone (q.tape.snap_mono _))
      (fun t h => lo _ t (by cash only [q.room,h]))
      (fun t h => hi _ t (by cash only [q.room,h]))
      (by intro i t v h k; unfold f; rw [(p b).snap_cell h,(p b).snap_cell k])
  have win b t : (x b).Best ((p b).snap t) (f b t) := by
    unfold f
    by_cases h : In q.A t
    · exact (w b).win _ ((g b).1 t h)
    rw [q.tape.outside _ h]
    by_cases e : t ≤ -q.stop
    · rw [(w b).lo e]
      exact (x b).top e
    have e : q.stop < t := by xtrop only [e,h,q.room]
    rw [(w b).hi e]
    exact (x b).bot e
  exact ⟨fun b =>
    ⟨x b,p b,Flag.make _ _ (grid b),grid b,⟨lo b _,hi b _⟩,win b,(g b).2⟩,
    by legal,fun _ => rfl⟩

end

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
