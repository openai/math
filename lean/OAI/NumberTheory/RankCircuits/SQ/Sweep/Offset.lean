/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Config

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

/-- Drawn displacement, in (-radius,radius]. -/
def o (i) (u : q.game.O i) := (q.roll i).grid.right u

/-- Obtain an offset by snapping. -/
def toss (i) (t : ℝˢ) : q.game.O i := (q.roll i).slot t

@[legal] theorem legal_o : Legal q.o := Deck.legal_pi fun _ => by unfold o; legal
@[legal] theorem legal_toss : Legal q.toss := Deck.legal_pi fun _ => Rail.legal_slot _

theorem o_bounds (i u) : Rail.In (q.radius i) (q.o i u) := (q.roll i).right_in u

theorem toss_bounds (i) {t} (h : Rail.In (q.radius i) t) :
    t ≤ q.o i (q.toss i t) ∧ q.o i (q.toss i t) < t + q.dt := (q.roll i).snap_bounds h

/-- Charging identity for offset integrals. -/
theorem mean (i) (f : q.game.O i → z.G.R) (l : Legal f := by legal) :
    q.p i * q.game.mean i f = q.α i * (q.roll i).area (fun t => f (q.toss i t)) := by
  let s := q.roll i
  have : z.G.Small s.grid.cell := inferInstance
  have sm := s.small_cell (by xtrop only [q.radius_ok i]) q.dt_ok.2.2.1
  change _ * (Trial.uniform s.grid.cell sm).avg f =
    _ * s.area (fun t => f (s.slot t))
  rw [Trial.uniform_avg s.grid.cell sm f l,s.slot_area f l,p,r]
  rw [mul_comm 2 (q.α i),mul_assoc (q.α i),← s.length]
  field_simp [(z.G.small_card_pos s.grid.cell).ne']

theorem mean_shift (i) (t : ℝˢ) (f : ℝˢ → z.G.R) (l : Legal f := by legal) :
    q.p i * q.game.mean i (fun u => f (t+q.dt-q.o i u) - f (t-q.o i u)) =
      q.ε * q.α i * (f (t+q.radius i) - f (t-q.radius i)) := by
  rw [q.mean i _]
  let s := q.roll i
  have h := s.difference (fun x => -f (t-x))
  have diff :
      s.area (fun x => f (t+q.dt-q.o i (q.toss i x)) - f (t-q.o i (q.toss i x))) =
        q.ε * (f (t+q.radius i) - f (t-q.radius i)) := by
    refine Eq.trans ?_ (h.trans ?_)
    · focus_sum
      intro x
      rw [show t - (s.snap x - q.dt) = t+q.dt-s.snap x by ring]
      change f (t+q.dt-s.snap x) - f (t-s.snap x) = _
      ring
    · rw [neg_sub_neg,sub_neg_eq_add]
      rfl
  rw [diff]
  ring

/-- Left shares for bottom, right shares for top. -/
def left : q.game.Share where
  test i u := q.o i u ≤ q.bias i
  legal := by intro; legal

def right : q.game.Share where
  test i u := -q.bias i < q.o i u
  legal := by intro; legal

theorem low_mark {i u} (h : q.right.test i u) {t} (le : t ≤ -q.stop) :
    t - q.o i u ≤ -q.wall i := by
  change -q.bias i < _ at h
  xtrop only [h,q.o_bounds i u,le,q.trigger i]

theorem high_mark {i u} (h : q.left.test i u) {t} (lt : q.stop < t) :
    q.wall i < t - q.o i u := by
  change q.o i u ≤ q.bias i at h
  xtrop only [h,q.o_bounds i u,lt,q.trigger i]

private theorem area_left (i) {w : ℝˢ} (m : Mark q.η w) (h : |w| ≤ q.radius i) :
    (q.roll i).area (fun x => if q.o i (q.toss i x) ≤ w then 1 else 0) =
      q.r i + z.G.res w :=
  (q.roll i).area_left (((q.roll i).mem w).mpr
    ⟨q.refines.trans m, (abs_le.mp h)⟩)

theorem left_part (i) :
    q.p i * q.left.part i = q.α i * (q.r i + z.G.res (q.bias i)) := by
  rw [Game.Share.part,q.mean i _,← q.area_left i (q.bias_mark i) (q.bias_bound i)]
  focus_sum
  intro x
  by_cases h : q.o i (q.toss i x) ≤ q.bias i <;> simp [left,h]

theorem right_part (i) :
    q.p i * q.right.part i = q.α i * (q.r i + z.G.res (q.bias i)) := by
  rw [Game.Share.part,q.mean i _]
  apply congrArg
  have gap : q.r i + z.G.res (q.bias i) =
      (q.roll i).area (fun _ => 1) - (q.r i + z.G.res (-q.bias i)) := by
    rw [Rail.area_const,r]
    xrtrop only [q.bias_bound i,q.radius_ok i]
  rw [gap,← q.area_left i (q.bias_mark i).neg (by rw [abs_neg]; exact q.bias_bound i)]
  focus_sum; intro x
  by_cases h : q.o i (q.toss i x) ≤ -q.bias i <;> simp [right,← not_le,h]

theorem covers (w : q.game.Share)
    (eq : ∀ i, q.p i * w.part i = q.α i * (q.r i + z.G.res (q.bias i))) :
    q.H ≤ q.game.covered w := by
  have sm i : z.G.Mod (q.alpha i * (q.s i).nu * q.bias i) := by
    xtrop only [q.speed_ok i,q.good i,q.bias_bound i,q.radius_ok i]
  have id : q.game.covered w =
      q.H + z.G.res (∑ i, q.alpha i * (q.s i).nu * q.bias i) := by
    rw [Game.covered,H_sum,res_sum _ (fun i _ => sm i)]
    focus_sum; intro i
    change q.p i * q.ν i * w.part i = _
    rw [mul_right_comm,eq,p,ν,α]
    rw [Scale.res_mul (by xtrop only [q.speed_ok i,q.good i])
          (by xtrop only [q.bias_bound i,q.radius_ok i]),
        Scale.res_mul (by xtrop only [q.speed_ok i]) (by xtrop only [q.good i])]
    ring
  rw [id]
  apply le_add_of_nonneg_right
  xrtrop only [q.force,mod_finset_sum Finset.univ (fun i _ => sm i)]

variable [Soundness]

theorem forced_top {t} (h : t ≤ -q.stop) (g : q.game.Profile)
    (hi : ∀ i u, t - q.o i u ≤ -q.wall i → g.gate i u = ⊤) :
    q.game.Win g (q.tilt t) ⊤ := by
  refine q.game.win_top g q.right
    (fun i u his => hi i u (q.low_mark his h)) ?_
  have e := q.tilt_anti (show t ≤ 0 by xtrop only [q.stop_ok,h])
  have c := q.covers q.right q.right_part
  rw [tilt, q.clock_eq (by xtrop only [q.span_ok]),Scale.res_zero] at e
  unfold H at *
  cash only [c,e]

theorem forced_bot {t} (h : q.stop < t) (g : q.game.Profile)
    (lo : ∀ i u, q.wall i < t - q.o i u → g.gate i u = ⊥) :
    q.game.Win g (q.tilt t) ⊥ := by
  refine q.game.win_bot g q.left
    (fun i u his => lo i u (q.high_mark his h))
    ((q.tilt_anti (show 0 ≤ t by xtrop only [q.stop_ok,h])).trans ?_)
  simpa [tilt,q.clock_eq (t := 0) (by xtrop only [q.span_ok])] using
    q.covers q.left q.left_part

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
