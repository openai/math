module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Older
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Telephony.Pager
import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim.Firing

/-!
# Derivation of older treaty

Reprise just the installation (Pager) of yellow verdicts, with the
more parsimonious purchase of shared winners (no new regime).
Some code duplicated from Pager and Pale—not factoring due to
large fan-out of old files.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary

open Point Terrain Supply _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {S : FieldSetup F} {B : Backdrop}
  {good : ∀ o : Outpost B, S.Scope o.p → Prop}
  {I : Type} {T : I → WireSys B.N} {p q : Claim S T}
  {D : Daylight S} {U : UFrame I} {z : I → Badge → ℕ} {A : Badges}
  {b : Col} {f : Face} {t : Tuner}
  {φ : ∀ i, Broadcast S B (T i) f t}

namespace OlderDouble

lemma spark (g : p.Fife D U z A b φ) (k : q.Fife D U z A b φ)
    (sh : p.OlderShares U z A b q) (normal : Normalized U z A)
    {E : Dress} (w : E.Sewn U z A) (e : E.f = insert b A.face)
    (x : g.play.s.Festival g.play.o E) :
    Rack.Spark z A E.hull U p q where
  sub := w.sub.trans E.keep_sub
  slots := g.slots_eq e
  flight := w.sky.rocket.flight
  fast := ⟨_,w.anchor,w.sky.rocket.fast⟩
  first := g.gloss w e
  second := k.gloss w e
  usual := x.usual
  paid := x.paid
  full := x.full
  common := by
    have sub := w.sub.trans E.keep_sub
    have face := E.hull_face.trans e
    refine sh _ _ (by rw [g.vib.slot, g.slots_eq e, g.dawn.slots]) w.sky.rocket.mild
      ⟨face.le, w.sky.rocket.flight⟩ sub face (fun _ _ _ => rfl)
      _ w.anchor w.sky.rocket.fast ?_
    obtain ⟨a, h, en⟩ := normal
    have eq : a = E.a := h.unique ⟨w.anchor, fun _ j => w.sky.rocket.fast.2 _ (sub j)⟩
    exact eq ▸ en

lemma ring (phones : Telephony good)
    (gp : good p.o p.l) (gq : good q.o q.l)
    (g : p.Fife D U z A b φ) (k : q.Fife D U z A b φ)
    (sh : p.OlderShares U z A b q)
    (matchP : g.play.Matched k.play)
    (normal : Normalized U z A)
    (η : ℝ) (he : 0 < η) :
    ∃ W, Claim.Pilot U z A p q η W ∧ W.face = insert b A.face := by
  obtain ⟨m,xs,ys⟩ := (g.screen.and k.screen).exists
  obtain ⟨a,ha,en⟩ := normal
  have r : Rocket U z a A := ⟨ha,en,g.dawn.mild,g.glow.year⟩
  obtain ⟨ok,phones,on⟩ := phones
  have gp : ok g.play.o g.play.l := on gp
  have gq : ok k.play.o k.play.l := on gq
  have v := phones.traffic (a := g.play) (a' := k.play) gp gq matchP m η he
  have x := (phones.sub gp g.play.s).festival
    (g.play.s.usual_regular (p.run.zoom z) (phones.income gp)) (phones.ranks gp)
  have y := (phones.sub gq k.play.s).festival
    (k.play.s.usual_regular (q.run.zoom z) (phones.income gq)) (phones.ranks gq)
  obtain ⟨_,⟨n,hn,v⟩,x,y,d⟩ :=
    (v.and_eventually (x.and (y.and (Dress.ready r (Finset.subset_insert b _))))).exists
  obtain ⟨E,w,e,ew,hn⟩ := d n hn
  obtain ⟨G,j,v⟩ := v E ew hn (g.wears w e) (k.wears w e)
  replace x := x E ew (g.wears w e)
  replace y := y E ew (k.wears w e)
  let : (p.run.during U).CI := g.play.s.ci
  exact ⟨_, Rack.launch (spark g k sh ⟨a,ha,en⟩ w e x)
    (g.service w e x xs j.fits j.thin j.left)
    (k.service w e y ys j.fits j.thin j.right)
    (g.surplus w e x v), E.hull_face.trans e⟩

open Claim

lemma yellow (phones : Telephony good)
    (gp : good p.o p.l) (gq : good q.o q.l)
    (h : OlderDouble D U z A b f φ p q) (normal : Normalized U z A) :
    Yellow U z A p q := by
  intro η he
  have g : p.pale.Fife D U z A b φ :=
    ⟨h.fst.pale, h.first.vibrato.pale, h.fst.pale_ok⟩
  have l : q.pale.Fife D U z A b φ :=
    ⟨h.snd.pale, h.second.vibrato.pale, h.snd.pale_ok⟩
  have matchP : g.play.Matched l.play :=
    ⟨h.first.span.trans h.second.span.symm, h.mask, h.yaw, rfl⟩
  have sh : p.pale.OlderShares U z A b q.pale := by
    intro C w s m o a b c d e j k
    exact (h.shares C w s m o a b c d e j k).imp fun x =>
      And.imp (wins w C p x).mpr (wins w C q x).mpr
  obtain ⟨W,k,face⟩ :=
    ring (p := p.pale) (q := q.pale) phones gp gq g l sh matchP normal η he
  refine ⟨W, ?_⟩
  obtain ⟨x, hp,hq,s,c⟩ := k.sensor
  refine ⟨k.sub,k.slots,k.flight,k.fast,h.fst.gloss h.first.vibrato k.slots face k.flight,
    h.snd.gloss h.second.vibrato k.slots face k.flight,(pale_rich z W p).mp k.paid,x,?_,?_,?_,?_⟩
  · change (p.lease z W).job.Strong _ _ _
    rw [← pale_job]
    exact hp
  · change (q.lease z W).job.Strong _ _ _
    rw [← pale_job]
    exact hq
  · change (p.lease z W).job.Small _ _ _ _
    rw [← pale_job]
    exact s
  · rw [← pale_job]
    exact c

omit [Serre.Available] in
lemma symm (h : OlderDouble D U z A b f φ p q) : OlderDouble D U z A b f φ q p :=
  ⟨h.snd, h.fst, h.second, h.first, h.mask.symm, h.yaw.symm,
    fun C w s m o a b c d e j k =>
      (h.shares C w s m o a b c d e j k).imp fun _ => And.symm⟩

lemma leads [∀ i, (T i).Attained] (phones : Telephony good)
    (light : ∀ {o l}, good o l → o.Bright l D)
    (gp : good p.o p.l) (gq : good q.o q.l)
    (h : OlderDouble D U z A b f φ p q) :
    p.Leads U z A q := by
  obtain ⟨_,m,_⟩ := h.fst.dawn
  obtain ⟨z', e, k⟩ := normalize h.fst.year m.slots
  have d : OlderDouble D U z' A b f φ p q :=
    { h with
      fst := h.fst.zoom e
      snd := h.snd.zoom e
      shares := fun C w s m o a b c =>
        h.shares C w s m o a b (fun i j hj => (e i j hj).trans (c i j hj)) }
  have y := yellow phones gp gq d k
  have r := Claim.daisy d.fst d.snd (light gp) (light gq) y
  exact (r.zoom e.symm).leads

end OlderDouble

public theorem Telephony.olderTreaty (phones : Telephony good)
    (light : ∀ {o l}, good o l → o.Bright l D) (t : Treaty D good) :
    OlderTreaty D good where
  peer gp gq h :=
    ⟨t.valid gp h.fst, t.valid gq h.snd,
     OlderDouble.leads phones light gp gq h,
     OlderDouble.leads phones light gq gp h.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Notary
