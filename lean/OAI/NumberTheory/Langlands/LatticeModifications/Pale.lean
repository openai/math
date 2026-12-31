module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Quasi
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same

/-! Canonical side on ordinary slots. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

open FieldSetup.Scope.Quake Terrain _root_.Filter Supply Rates

private lemma traj_ord {q : l.Quake} (x : q.Pair) (h : q.shape.Ordinary)
    (s t) (d : S.Dial) :
    (x.site s).traj d = (x.site t).traj d := by
  let b := (x.site s).base
  have : ∀ (i : (q.solo s).String false) (j : (q.solo t).String false),
      Ident i j → (q.solo s).traj b i d = (q.solo t).traj b j d := by
    rw [(same_of h s t).solo_eq]
    intro i j h
    rw [h.eq]
  have g := ordinary_pair h x s t
  exact this _ _ ⟨g.lat, g.aux⟩

open Classical in
def Terrain.pale (t : Terrain l y) : Terrain l y :=
  { t with side := fun c => if (y c.1).Ordinary then false else t.side c }

namespace Terrain

variable {t : Terrain l y} {f : Face}

lemma pale_false {c : Col} (h : (y c.1).Ordinary) : t.pale.side c = false := ite_eq_left h

lemma pale_traj (c : Col) (x : (t.venue.quake c.1).Pair) (d) :
    (x.site (t.pale.side c)).traj d = (x.site (t.side c)).traj d := by
  by_cases h : (y c.1).Ordinary
  · exact traj_ord x h ..
  rw [show t.pale.side c = t.side c from ite_eq_right h]

lemma Legal.pale (h : Legal f t) : Legal f t.pale := by
  refine { h with chamber := ?_ }
  intro c hc
  have : (y c.1).order (t.pale.side c) = (y c.1).order (t.side c) := by
    by_cases o : (y c.1).Ordinary
    · rw [pale_false o]
      cases t.side c
      · rfl
      exact o
    rw [show t.pale.side c = t.side c from ite_eq_right o]
  rw [this]
  exact h.chamber c hc

lemma Fits.pale (h : Fits f t) : Fits f t.pale :=
  ⟨h.legal.pale,h.openQ,h.dividedQ⟩

lemma Climate.pale {I : Type} {U : UFrame I} {T : I → Terrain l y}
    (h : Climate U f T t) : Climate U f (pale ∘ T) t.pale where
  toLegal := h.toLegal.pale
  venue := h.venue
  side c hc := (h.side c hc).mono fun i hi => by simp [Terrain.pale,hi]
  colors := h.colors

lemma pale_path (d : Trigger S f) (c : t.Center f) (b) :
    d.path (t := t.pale) c b = d.path c b :=
  congrArg (fun r => Traj.shift r d.shift) (congrFun (pale_traj d.col.val
    ((c d.slot).offset d.offset) (d.dial t)) b)

lemma pale_film {R : Reel S.clock} (n : NetCmd S f R) (c : t.Center f) :
    n.film (t := t.pale) c = n.film c :=
  funext fun _ => funext fun _ => pale_path ..

lemma pale_songs {Z} (P : t.venue.Pose Z) (b) (hb) (m) (j) :
    P.songs t.pale.sched b hb m j = P.songs t.sched b hb m j := by
  funext r
  exact congrArg (fun x => Traj.shift x (S.chassis.shift m j r))
    (congrFun (pale_traj b.col ((P.pair ⟨_,hb⟩).offset (P.offset b))
      (S.dial (t.colors b.col) _)) _)

end Terrain

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} {o : Outpost B}
  {l : S.Scope o.p} {f : Face}

namespace Mission

def pale (x : Mission W o l y) : Mission W o l y :=
  { x with terrain := Terrain.pale ∘ x.terrain }

lemma Reads.pale {x : Mission W o l y} {c : x.Seat f}
    {m : Micro} {w : Stock m} {R : Reel S.clock} {b : Band S.chassis R}
    {cap L} {g : R.Groups} {M : b.Layout B.rates g w} {a : M.Prep o.vox} {k n p}
    (h : x.Reads c b cap L a k n p) :
    x.pale.Reads c b cap L a k n p where
  receives := h.receives
  encloses := h.encloses.mono fun j hj i => by
    change (n i).Hot g i (t := (x.terrain j).pale) (c j) L →
      Encloses _ _ _ _ _ ((n i).net (t := (x.terrain j).pale) _ _ _ _ _)
    unfold NetCmd.Hot NetCmd.net
    rw [pale_film]
    exact hj i

end Mission

lemma Broadcast.Screen.pale {t : Tuner} {φ : Broadcast S B W f t}
    {x : Mission W o l y} {c : x.Seat f} {w}
    (h : φ.Screen x c w) : φ.Screen x.pale c w where
  valid := h.valid
  tuner := h.tuner
  raw e k :=
    let ⟨_,_,l,v⟩ := h.raw e k
    ⟨_,_,l,fun n => (v n).imp fun _ => Mission.Reads.pale⟩
  heat e k :=
    let ⟨_,_,l,v⟩ := h.heat e k
    ⟨_,_,l,fun n => (v n).imp fun _ => Mission.Reads.pale⟩

namespace Notary.Claim

variable {I : Type} {T : I → WireSys B.N}
  {D : Daylight S} {U : UFrame I}

def pale (p : Claim S T) : Claim S T :=
  { p with run := fun i => (p.run i).pale, limit := p.limit.pale, fleck := p.fleck }

variable (z : I → Badge → ℕ) (A : Badges) (p : Claim S T)

lemma pale_cut :
    (p.pale.run.cap p.pale.limit z A).cut = (p.run.cap p.limit z A).cut := by
  funext i P
  let t := p.run.site i
  refine p.o.vox.weave.tuck_congr _ _ _ fun j _ => ?_
  change p.o.vox.signalCut _ _ _ t.pale.sched P j =
    p.o.vox.signalCut _ _ _ t.sched P j
  unfold Vox.signalCut
  split
  · refine congr (congrArg _ (funext (pale_songs (t:=t) P _ _ _))) rfl
  · rfl

private abbrev refill (cut : ∀ i : p.run.Log, (p.run.site i).venue.Pose A.slots →
      p.o.Cuts S (A.withZoom (z i.1))) :
    Capsule (fun _ => p.o.C) ((p.run.land p.limit z).poses A) :=
  { p.run.cap p.limit z A with cut }

private abbrev repaint (cut) : Lease (refill z A p cut) :=
  ⟨(p.lease z A).area,(p.lease z A).r⟩

lemma wins (x) :
    p.pale.run.Wins U p.pale.limit z A x = p.run.Wins U p.limit z A x :=
  congrArg₂ (fun c ok => (refill z A p c).Award (p.run.during U)
    ok (p.limit.sched.harvest A)
    (p.run.lifted x)) (pale_cut z A p)
    (show (p.pale.run.land p.pale.limit z).Allows A = (p.run.land p.limit z).Allows A by
      funext n i x
      exact propext ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩)

def Rich [Serre.Available.{0}] (U : UFrame I) :=
  ∃ hc, ∀ v : Viewport (p.run.during U), v.Macro → ∀ d > 0,
    (p.lease z A).Paid hc v d p.u

lemma pale_rich [Serre.Available.{0}] :
    Rich z A p.pale U = Rich z A p U :=
  congrArg (fun c => ∃ hc, ∀ v : Viewport (p.run.during U),
    v.Macro → ∀ d > 0, (repaint z A p c).Paid hc v d p.u) (pale_cut z A p)

lemma pale_job : (p.pale.lease z A).job = (p.lease z A).job :=
  let f : _ → PointJob _ (p.run.cap p.limit z A).bundle :=
    fun c => (repaint z A p c).job
  congrArg f (pale_cut z A p)

variable {p z A} {b : Col} {t : Tuner} {φ : ∀ i, Broadcast S B (T i) f t}

omit [VelocityKit] in
lemma Glow.pale (h : p.Glow D U z A) :
    p.pale.Glow D U z A := by
  obtain ⟨_,k,m⟩ := h.dawn
  exact ⟨h.works,h.year,⟨_,⟨k.climate.pale,k.flight,k.ordinary,k.slots,k.mild,
    k.native,k.lets⟩,m⟩,h.fits.pale⟩

lemma Vibrato.pale (h : p.Vibrato U A b f φ) :
    p.pale.Vibrato U A b f φ := by
  obtain ⟨_,s,_,t,e⟩ := h.beat
  exact ⟨h.shaft,h.slot,h.hub,h.climate.pale,_,s,_,t,
    e.mono fun _ => Exists.imp fun _ g => ⟨g.1.pale,g.2⟩⟩

variable {q : Claim S T}

lemma quasi_pale (h : QuasiDouble D U z A b f φ p q) :
    QuasiDouble D U z A b f φ p.pale q.pale :=
  ⟨h.fst.pale,h.snd.pale,h.first.pale,h.second.pale,h.mask,h.yaw,h.span,
    fun C w s m o => (h.shares C w s m o).imp fun x =>
      And.imp (wins w C p x).mpr (wins w C q x).mpr⟩

lemma Glow.gloss (g : p.Glow D U z A) (k : p.Vibrato U A b f φ) {W : Badges}
    (slot : W.slots = A.slots)
    (face : W.face = insert b A.face)
    (flight : Flight U W Badge.chip (fun i => (lens (z i)).micro)) :
    p.Gloss U z W := by
  have hc := k.climate
  rw [← face] at hc
  refine ⟨⟨g.works,hc.valid ⟨by rfl, flight.reindex (p.run.down U)⟩⟩,
    hc,⟨hc.toLegal,?_,?_⟩⟩
  all_goals
    have hs (A : Badges) : A.face.slots = A.slots := Finset.image_image ..
    rw [hs,slot,← hs]
  · exact g.fits.openQ
  · exact g.fits.dividedQ

structure Pale (p : Claim S T) : Prop where
  limit_false (c : Col) : c.1 = p.j → p.limit.side c = false
  side (i) (c : Col) : c.1 = p.j → (p.run.site i).side c = false

omit [VelocityKit] in
lemma Glow.pale_ok (g : p.Glow D U z A) : Pale p.pale :=
  let ⟨_,k,_⟩ := g.dawn
  ⟨fun _ h => pale_false (h ▸ k.ordinary),fun _ _ h => pale_false (h ▸ k.ordinary)⟩

variable [Serre.Available.{0}]

lemma unpale (h : QuasiDouble D U z A b f φ p q)
    {η W} (k : Pilot U z A p.pale q.pale η W) (face : W.face = insert b A.face) :
    Pilot U z A p q η W := by
  obtain ⟨x, hp,hq,s,c⟩ := k.sensor
  refine ⟨k.sub,k.slots,k.flight,k.fast,h.fst.gloss h.first k.slots face k.flight,
    h.snd.gloss h.second k.slots face k.flight,(pale_rich z W p).mp k.paid,x,?_,?_,?_,?_⟩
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

end Notary.Claim
end OAI.NumberTheory.Langlands.LatticeModifications
