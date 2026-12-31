module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Flux
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.TillLink
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-!
# Fueling the paid station
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

open Supply PIT Emission Lab

variable [Serre.Available.{0}]
  {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t : Torches x p}

variable (g : t.Backed U F a m b s)
include g

lemma Backed.exterior : (t.bill U F a m).Exterior :=
  g.choose_spec.age.roomy.region

lemma Backed.setup [DayLaw] : (t.bill U F a m).Setup :=
  let v := g.choose_spec.age.prod.toSetup
  ⟨v.station,v.roles,v.regions,v.guard,v.grown,v.stamp⟩

lemma Backed.production [Forge.DialLaw]
    (peer : (t.duo F a m).Peer (m.station U F) (head F a))
    (w : (t.bill U F a m).Stocked (F.light s)) :
    (t.bill U F a m).Production (wedge F a).cone (F.light s) := by
  have n := g.choose_spec.age.nonempty
  have l := g.choose_spec.lit
  obtain ⟨_,v⟩ := g.make peer (fan_live l.unary l.pos)
  exact w.production (v.calibrated g).pencil (fan_enters n l.pos) (fan_covers n l.pos)

section

omit g

structure Fueled (t : Torches x p) (U) (F) (a) (m) (b) (s) : Prop where
  backed : t.Backed U F a m b s
  peer : (t.duo F a m).Peer (m.station U F) (head F a)
  keystone : Keystone (t.decree U F a m) (t.office F a m)
  sent : (t.bill U F a m).Sent (t.office F a m)
  polished : (t.bill U F a m).Polished (wedge F a).cone (F.light s)

lemma Backed.fueled [Service] (h : t.Backed U F a m b s) : t.Fueled U F a m b s :=
  ⟨h,h.life.peer,h.life.keystone,h.life.sent,h.life.polished⟩

abbrev Passport (t : Torches x p) (U) (F) (a) (m) :=
  TillLink ((x.stage U).bill F m) (t.bill U F a m) (t.entrance U F a m)
    F.cone (railPath F) 1

variable [CanvasLaw] [CastLaw] [Test.RFLaw] [PackLaw] [DayLaw]

lemma Fueled.valid (h : t.Fueled U F a m b s) (l : t.Passport U F a m) (c z) :
    BP.Valid c (railPath F) (t.gadget U F a m z) := by
  have u := h.backed.choose_spec
  have : Nonempty F := u.age.nonempty.to_subtype
  have safe : (railPath F).Safe F.cone (wedge F a).cone := wedge_safe u.lit.pos
  exact ⟨u.age.prod.valid.ready,Venue.staffed (u.age.prod.valid.bench c),
    (Venue.staffed (h.polished.valid.bench z)).license safe,
    l.sold u.age.polished h.polished c z safe⟩

lemma Fueled.life (h : t.Fueled U F a m b s)
    (l : Covered x U p → Nonempty (t.Passport U F a m)) :
    t.Life U F a m (F.light s) :=
  ⟨h.peer,h.keystone,h.sent,h.backed.exterior,h.polished,
    fun c => h.valid (l c).some⟩

end

lemma Backed.fuel [Forge.DialLaw] [DayLaw] [SwitchgearAPI]
    (peer : (t.duo F a m).Peer (m.station U F) (head F a))
    (key : Keystone (t.decree U F a m) (t.office F a m))
    (laws : (t.office F a m).Laws (t.decree U F a m))
    (verified : (t.bill U F a m).reader.Verified (t.decree U F a m))
    (rich : (t.bill U F a m).test.Rich (F.light s)) :
    t.Fueled U F a m b s :=
  have sent : (t.bill U F a m).Sent (t.office F a m) := ⟨key.fluent,laws,rfl⟩
  ⟨g,peer,key,sent,SwitchgearAPI.sent sent g.exterior
    (g.production peer ⟨g.setup,g.basic,key.rise,verified,rich⟩)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches
