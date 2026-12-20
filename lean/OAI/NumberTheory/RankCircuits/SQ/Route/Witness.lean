/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Route.Reserve

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
variable [Soundness]

namespace PaidFlag

variable {s : Slot} (ok : s.Good k.f) {U V : (z.X s).Flag}

include ok

theorem inf (u : k.PaidFlag s U) (v : k.PaidFlag s V) :
    k.PaidFlag s (U ⊓ V) :=
  ⟨u.fits.inf v.fits, fun t => Paid.inf ok (u.cut t) (v.cut t)⟩

theorem sup (u : k.PaidFlag s U) (v : k.PaidFlag s V) :
    k.PaidFlag s (U ⊔ V) :=
  ⟨u.fits.sup v.fits, fun t => Paid.sup ok (u.cut t) (v.cut t)⟩

omit ok [Soundness] in
theorem shift (u : k.PaidFlag s U) {a} (small : k.f.Mod a) :
    k.PaidFlag s (U.shift a (by xtrop only [small])) :=
  ⟨u.fits.shift small, fun _ => by rw [Flag.cut_shift]; apply u.cut⟩

end PaidFlag

namespace Sweep

omit [Soundness] in
def lag (q : k.Sweep I) := q.dt + q.η

omit [Soundness] in
theorem lag_ok (q : k.Sweep I) : 0 ≤ q.lag ∧ q.lag ≤ 1 ∧ k.g.Tiny q.lag ∧ z.G.Mod q.lag := by
  unfold lag
  xtrop only [q.dt_ok,q.fine]

namespace Run

variable {q : k.Sweep I} (u : q.Run)

def frame (i h) := (u.target i).shift ((q.circle i).clip h) ((q.circle i).clip_mod h)
def probe (i d h) := u.answer i d ⊓ u.frame i h

@[legal] theorem legal_frame : Legal u.frame := Deck.legal_pi fun i => by unfold frame; legal
@[legal] theorem legal_probe : Legal u.probe := by unfold probe; legal

omit [Soundness] in
theorem clip_bound (q : k.Sweep I) (i h) : |(q.circle i).clip h| ≤ q.radius i := by
  unfold Span.clip
  cash only [(q.radius_ok i).1]

theorem frame_box (i h) : (u.frame i h).box (q.wall i + q.radius i) :=
  ((u.target_box i).shift _ _).mono (add_le_add le_rfl (clip_bound q i h))

theorem probe_box (i d h) : (u.probe i d h).box (q.A - 1) :=
  ((u.answer_box i d).mono (by linarith [q.room])).inf
    ((u.frame_box i h).mono (by linarith [q.cover i]))

variable (pd : u.Paid)
include pd

theorem target_paid (i) : k.PaidFlag (q.s i) (u.target i) := pd i

theorem floor_paid (i) : k.PaidFlag (q.s i) (u.floor i) :=
  (u.target_paid pd i).shift (by xtrop only [q.radius_ok i])

theorem ceiling_paid (i) : k.PaidFlag (q.s i) (u.ceiling i) :=
  (u.target_paid pd i).shift (by xtrop only [q.radius_ok i])

theorem frame_paid (i h) : k.PaidFlag (q.s i) (u.frame i h) :=
  (u.target_paid pd i).shift (by xtrop only [clip_bound q i h,q.radius_ok i])

variable [Tight]

theorem answer_paid (i d) : k.PaidFlag (q.s i) (u.answer i d) :=
  (u.portrait pd i d).paid

theorem reply_paid (i d) : k.PaidFlag (q.s i) (u.reply i d) :=
  .sup (q.good_f i) (.inf (q.good_f i) (u.answer_paid pd i d) (u.ceiling_paid pd i))
    (u.floor_paid pd i)

theorem probe_paid (i d h) : k.PaidFlag (q.s i) (u.probe i d h) :=
  .inf (q.good_f i) (u.answer_paid pd i d) (u.frame_paid pd i h)

theorem copy (i d e t) : (u.reply i d).cut t ⊆ₐ[k.g] (u.reply i e).cut t := by
  apply LeAt.weaken_eye (g := k.f) _ (by xtrop)
  have inc := (Depicts.unique (q.good_f i)
    ((u.portrait pd i d).cut t) ((u.portrait pd i e).cut t)).1
  unfold reply Span.clamp
  rw [Flag.cut_sup,Flag.cut_sup,Flag.cut_inf,Flag.cut_inf]
  apply Sub.leAt_iff.mpr
  intro x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := Sub.mem_sup.mp hx
  obtain ⟨m,n⟩ := Sub.mem_inf.mp hv
  exact Sub.mem_sup.mpr ⟨v,Sub.mem_inf.mpr ⟨Sub.leAt_iff.mp inc m,n⟩,w,hw,rfl⟩

theorem cover {i j} (apart : q.group i ≠ q.group j) (t d)
    {h} (hh : Rail.In (q.radius j) h) {e} (active : q.game.active j e)
    (pick : q.game.pick j e = q.toss j h) :
    (k.enter (q.s j)).image (u.carrier i t e) ⊆ₐ[k.g]
      (u.probe j d h).cut (t - q.lag) := by
  obtain ⟨src,gates⟩ := q.bank.le_run.mp (le_refl (u.carrier i t e))
  let V := (k.enter (q.s j)).image (u.carrier i t e)
  have via : V ⊆ₐ[k.f] (u.answer j d).cut (t - q.lag) := by
    have r : V ≤ k.loose (q.s j) (u.Z.cut t) := Hom.image_mono _ src
    have l := Tight.loose (q.good_f j) ((u.clean pd).cut t)
    have sub := (Depicts.unique (q.good_f j) l ((u.portrait pd j d).cut t)).1
    exact (LeAt.of_le r).trans (sub.trans (LeAt.of_le
      ((u.answer j d).antitone (sub_le_self t q.lag_ok.1))))
  have gate : V ≤ (u.frame j h).cut (t - q.lag) := by
    apply (gates j).trans
    rw [q.game.show_other _ _ (show j ≠ i from fun w => apart (by rw [w]))]
    apply (q.game.scene_other _ _ (u.x.play_anti
      (le_add_of_nonneg_right q.dt_ok.1.le)) apart.symm active).1.trans
    rw [pick,frame,Flag.cut_shift,(q.circle j).clip_eq hh.1.le hh.2]
    apply (u.target j).antitone
    unfold lag
    linarith [(q.toss_bounds j hh).2,(u.time_close t).1]
  rw [probe,Flag.cut_inf]
  apply LeAt.weaken_eye (g := k.f) _ (by xtrop)
  exact Sub.leAt_iff.mpr fun _ hx => Sub.mem_inf.mpr
    ⟨Sub.leAt_iff.mp via hx,Sub.leAt_iff.mp (LeAt.of_le gate) hx⟩

end Run

end Sweep

end OAI.NumberTheory.RankCircuits.SQ.Setup
