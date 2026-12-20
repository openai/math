/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Route.Witness

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}

section
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}

/-- Pulse for flag A vs its floor F, tested against W. -/
def pulse (A F W : X.Flag) := A.over W - F.over W

@[legal] theorem legal_pulse : Legal (@pulse G _ C) := by unfold pulse; legal

variable {A F : X.Flag} (le : F ≤ A)
include le

theorem pulse_nonneg (W) : 0 ≤ pulse A F W :=
  sub_nonneg.mpr (Flag.over_mono_left le _)

theorem pulse_anti : Antitone (pulse A F) := by
  intro U V h
  have g := A.over_sort U F V
  rw [inf_eq_right.mpr le,sup_eq_left.mpr le,inf_eq_left.mpr h,sup_eq_right.mpr h] at g
  unfold pulse
  linarith

theorem pulse_triangle (U V) : pulse A F V ≤ pulse A F U + U.over V := by
  have m := pulse_anti le (show U ≤ U ⊔ V from le_sup_left)
  unfold pulse at *
  have e := A.over_triangle (U ⊔ V) V
  have s : (U ⊔ V).over V = U.over V := by
    rw [Flag.over_eq,Flag.over_eq,sup_assoc,sup_idem]
  linarith [Flag.over_anti_right F (show V ≤ U ⊔ V from le_sup_right)]

end

namespace Run

variable [Soundness]
variable {q : Sweep k I} (u : q.Run) (d : I → q.game.D)

variable {i j : I} {X : z.H.Obj}

section
variable (R : CutMap (z.X (q.s i)) X) (T : CutMap (z.X (q.s j)) X)

/-- Layer charge at offset h. -/
def ping (h) :=
  pulse (R.map (u.reply i (d i))) (R.map (u.floor i)) (T.map (u.probe j (d j) h))

/-- In raw over units; not divided by volume. -/
def signal := (q.circle j).area (u.ping d R T)

@[legal] theorem legal_ping :
    Legal (fun X => @ping _ _ _ _ _ u d i j X) := by unfold ping; legal

@[legal] theorem legal_signal :
    Legal (fun X => @signal _ _ _ _ _ u d i j X) := by unfold signal; legal

theorem ping_nonneg (h) : 0 ≤ u.ping d R T h :=
  pulse_nonneg (R.map_mono (u.floor_le i (d i))) _

theorem signal_nonneg : 0 ≤ u.signal d R T := by
  unfold signal
  focus_sum
  exact u.ping_nonneg d R T

theorem frame_le (h) :
    pulse (R.map (u.reply i (d i))) (R.map (u.floor i)) (T.map (u.frame j h)) ≤
      u.ping d R T h :=
  pulse_anti (R.map_mono (u.floor_le i (d i))) (T.map_mono inf_le_right)

end

variable {p : HPrime} (a : k.Socket p (q.s i) X) (b : k.Socket p (q.s j) X)

variable [Tight]
variable (pd : u.Paid) (apart : q.group i ≠ q.group j) (sync : a.feed = b.feed)
include pd apart sync

private theorem ping_le {h} (hh : Rail.In (q.radius j) h) {e} (active : q.game.active j e)
    (pick : q.game.pick j e = q.toss j h) :
    u.ping d a.view b.view h ≤ₐ[k.g.v] (u.capture i p e a.r - u.capture i p e a.l).val := by
  let Y := b.view.map (u.probe j (d j) h)
  let W := Y.shift q.lag q.lag_ok.2.2.2
  let A := a.view.map (u.reply i (d i))
  let F := a.view.map (u.floor i)
  have change : pulse A F Y ≤ₐ[k.g.v] pulse A F W := by
    have le : F ≤ A := a.view.map_mono (u.floor_le i (d i))
    have loss : W.over Y ≤ max (z.G.res q.lag) 0 * X.dim :=
      Flag.over_le_of_le_shift (ma := q.lag_ok.2.2.2) le_rfl
    xrtrop only [pulse_triangle le W Y,loss,q.lag_ok,a.mod_dim]
  apply change.trans
  have ya : Y.box (q.A - 1) := (u.probe_box j (d j) h).map _
  have wb : W.box q.A := (ya.shift _ q.lag_ok.2.2.2).mono (by cash only [q.lag_ok])
  have ab : A.box q.A := (u.reply_box i (d i)).map _
  have fb : F.box q.A := (u.floor_box i).map _
  rw [pulse,← q.field.over ab wb,← q.field.over fb wb]
  unfold capture
  have := q.mass
  vfocus_sum
  intro t
  unfold W
  rw [Flag.cut_shift]
  have sp := (Paid.stable (q.good_f i) ((u.reply_paid pd i e).cut t)).split
  exact a.capture b sync (u.carrier i t e) _ ((u.floor i).cut t) _ _
    (sp.weaken (by xtrop)) (u.copy pd i (d i) e t)
    (u.cover pd apart t (d j) hh active pick)

theorem signal_gain :
    (q.α j * u.signal d a.view b.view).val ≤ₐ[k.g.v] u.gain i j p a.l a.r :=
  u.gain_rule i j a.l a.r (u.ping d a.view b.view)
    (fun _ hh _ => u.ping_le d a b pd apart sync hh)

theorem signal_tab :
    (q.α j * u.signal d a.view b.view).val ≤ₐ[k.g.v] u.tab i j p :=
  (u.signal_gain d a b pd apart sync).trans
    (by xrtrop only [u.gain_tab a.lit i j a.l a.r])

theorem signal_pot :
    (q.α j * u.signal d a.view b.view).val ≤ₐ[k.g.v]
      (u.pot i p a.r - u.pot i p a.l).val :=
  (u.signal_gain d a b pd apart sync).trans
    (by xrtrop only [u.gain_pot a.lit i j a.span])

end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
