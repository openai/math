module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar.Ramp

/-! # Taxiing with a vigilant kite, and proof of the charter law -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar

open scoped Ac
open _root_.CategoryTheory DG Punch

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {T : Type} [SmallCategory T]
    {B : Playbill M D ι} {G : Graph} {X : Punch B G T}
    {o : Office M D} {a b : Stamp M}

/-- Leg of a kite. -/
def Leg (w : Kite M a b) {c d} (f : Tape M c d) :=
  ∀ {P : ∀ {c d}, Tape M c d → Prop}, w.Rig (@P) → P f

variable [Serre.Available.{0}]

namespace Tower

variable (s : Tower o X) {r}
    (ha : X.placed a r) (hb : X.placed b r)
    {w : Kite M a b} (v : Vigil o B.edict B.reader B.outer w)
include s ha hb v

theorem elevator {c d} {f : Tape M c d} (leg : Leg w f) {x : X.Dot} (hx : x.Live) :
    Elevator o B.edict B.reader (x.endCell c) (x.endCell d) (wing f x.body.box) := by
  have draft := s.toTaut.draft hx
  have p := s.toTaut.fits ha x
  have q := s.toTaut.fits hb x
  obtain ⟨u,u',n⟩ := leg (v.blows _ _ draft p q)
  have h : Val B.edict (x.endCell c) := ⟨u,hx⟩
  have h' : Val B.edict (x.endCell d) := ⟨u',hx⟩
  have i := s.laws.rules h
  have j := s.laws.rules h'
  have hoist : Hoist o B.edict.st (x.endCell c) (x.endCell d) (wing f x.body.box) := by
    refine ⟨(Tape.neutral_iff_air ..).mp n,fun k => ?_⟩
    obtain ⟨send,fill⟩ := leg (v.fords hx k _ draft p q)
    exact le_antisymm ((i.sends_iff j (f.wr _) k k).mp send) ((i.fills_iff j (f.wr _) k k).mp fill)
  have t := hoist.ticket s.laws h h' ((leg v.clear).wr s.guard x.body.box)
  exact ⟨hoist,t,leg (v.watch _ _ draft p q) t hoist⟩

theorem hop {c d} {f : Tape M c d} (leg : Leg w f) :
    Apron.Taxi o (ramp X c) (ramp X d) :=
  Apron.taxi s.toBase (s.allows_ramp c) (s.allows_ramp d) (fun x => wing f x.body.box)
    (fun u => s.ramp_square f (leg v.support) u) (fun hx => s.elevator ha hb v leg hx)

theorem across : Apron.Taxi o (gate X a) (gate X b) :=
  let p : Leg w w.la := fun z => z.1
  let q : Leg w w.lm := fun z => z.2.1
  let u : Leg w w.rb := fun z => z.2.2.1
  let j : Leg w w.rm := fun z => z.2.2.2
  s.turn ha (fun hx => (s.elevator ha hb v p hx).permit.source.swarm) v.weaves
    |>.trans (s.hop ha hb v p)
    |>.trans (s.hop ha hb v q).symm
    |>.trans (s.hop ha hb v j)
    |>.trans (s.hop ha hb v u).symm
    |>.trans (s.turn hb (fun hx => (s.elevator ha hb v u hx).permit.source.swarm) v.weaves).symm

end Tower

/-! ## First, overdrive -/

namespace Tower
variable (s : Tower o X)
include s

omit [Serre.Available] in
theorem here : X.placed B.stamp 1 :=
  Abacus.placed_reset (a := X.abacus B.stamp) s.setup s.ruler.accepts _

omit [Serre.Available] in
theorem initial [CastLaw] {n} (h : B.Stocked n) : Ready o X B.stamp := by
  have g : X.Good B.stamp := s.toTaut.good s.here
  refine ⟨g,fun {x y} u hx hy => ⟨g hx, g hy, s.allows_gate _ u, ?_⟩⟩
  have p : B.roll.live (X.seeds.obj x.i) (X.ruler.packet _ s.ruler.accepts x.t) :=
    (x.live_iff B.stamp).mpr hx
  have q : B.roll.live (X.seeds.obj y.i) (X.ruler.packet _ s.ruler.accepts y.t) :=
    (y.live_iff B.stamp).mpr hy
  have v := s.laws.valid.toAdmits
  cases u with
  | nav i f => exact s.setup.pass_packet v p q (s.ruler.go f)
  | stroke e t => exact h.cast.pass v (X.seeds.map e) _ p q

theorem amp [FlywheelFactory] (ha : Ready o X a)
    {E r} (p : Slipstream B.edict.st o.toViewer E r) (h : X.placed (a.overdrive E) r) :
    Ready o X (a.overdrive E) := by
  obtain ⟨f⟩ := FlywheelFactory.makes X a E
  let b := a.overdrive E
  let U x := p.bear (f.via x)
  have g : X.Good b := s.toTaut.good h
  refine ⟨g,fun {x y} u hx hy => ?_⟩
  have d := ha.auth u hx hy
  apply (ticket_iff s.laws (g hx) (g hy) (f := u.map b) (s.allows_gate b u)).mpr
  intro k
  have cut (x : X.Dot) :
      (U x).hom.push (p.relay.af.sub (o.airRoom B.edict.st (x.plate a) k)) =
        o.airRoom B.edict.st (x.plate b) k :=
    p.cut _ _ (f.cuts x)
  rw [← cut x, ← cut y, ← Mor.seq_push, ← p.bears _ _ (f.square u),
    Mor.seq_push, ← p.relay.exact.sub_push]
  exact (U y).hom.push_mono (p.relay.af.sub_mono
    ((ticket_iff s.laws d.source d.target d.clear).mp d k))

end Tower

theorem Charter.switch [CastLaw] [FlywheelFactory] {n} (c : Charter B o)
    (e : B.Exterior) (h : B.Stocked n)
    (rul : X.ruler.Runs B.edict) {r} (hb : X.placed b r) :
    ∃ F, F.Scales r ∧ Nonempty ((X.abacus b).Switch B X.seeds F) := by
  have s : Tower o X :=
    ⟨⟨c.pilot, h.basic.guard.mono fun _ z => z.1⟩, h.taut c.pad rul⟩
  have g := s.here
  obtain ⟨E,u,sc,bal⟩ := Stamp.assist g.scaled hb.scaled hb.pos
  have p : Slipstream B.edict.st o.toViewer E r := ⟨s.laws.full,hb.pos.le,u⟩
  have ha : X.placed (B.stamp.overdrive E) r := ⟨hb.pos,sc,g.packet,g.seed⟩
  have i := s.initial h
  have j := s.amp i p ha
  obtain ⟨F,sF,⟨m⟩⟩ := c.boost X B.stamp E hb.pos u i j
  obtain ⟨_,v⟩ := c.vigil e bal
  exact ⟨F,sF,⟨m.trans ((s.across ha hb v).roll j).some⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar

namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem charterLaw [CastLaw] [FlywheelFactory] : CharterLaw where
  polished c e s := by
    refine ⟨s,?_⟩
    intro T _ G a r f h p
    exact c.switch (X := ⟨f,a.ruler⟩) (b := a.stamp) e s.toStocked h p

end OAI.NumberTheory.Langlands.LatticeModifications
