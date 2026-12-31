module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.DeckNetwork
public import OAI.NumberTheory.Langlands.LatticeModifications.Traverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Scope

/-! # Weaving at open concourses -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Concourse
variable [VelocityKit.{0}] {W : Palace S} {x : Concourse W} {G K L : Face}
  {A : x.Spot G} {B : x.Spot K} {C : x.Spot L} {i j k : x.Pad}

lemma Fits.earlier (f : x.Fits K i) (t : x.P.Thin G K) :
    x.Fits G i :=
  (sector_sub t.sub).apt f

namespace Spot

lemma Weaves.series (a : A.Weaves B) (b : B.Weaves C) : A.Weaves C :=
  ⟨a.thin.series b.thin,a.deck.trans b.deck,
   (Theme.agree_equivalence _).trans a.agree (Agenda.Agree.sub B.act.under.valid a.deck b.agree)⟩

lemma from_earlier (B : x.Spot K) (t : x.P.Thin G K) :
    (B.earlier t).Weaves B :=
  ⟨t,le_rfl,(Theme.agree_equivalence _).refl _⟩

lemma weaves (A : x.Spot G) : A.Weaves A :=
  ⟨.self ..,le_rfl,(Theme.agree_equivalence _).refl _⟩

lemma Weaves.split (a : A.Weaves B) : A.Weaves (B.earlier a.thin) :=
  ⟨.self ..,a.deck,a.agree⟩

lemma last_mem (A : x.Spot G) : A.d.last ∈ A.d :=
  A.act.under.valid.last_mem A.act.under.nonempty

lemma tempo_valid (A : x.Spot G) : A.tempo.Valid := A.act.under.valid.tempo _ A.last_mem

lemma Weaves.le (a : A.Weaves B) : A.tempo ≤ B.tempo :=
  (B.act.under.valid.le_last (a.deck A.last_mem)).1

lemma Anchor.weaves (a : A.Anchor i) : (x.stop A.thin a.fit).Weaves A :=
  ⟨.self ..,Finset.singleton_subset_iff.mpr a.mem,a.agree⟩

lemma Last.tempo (b : A.Last j) : j.tempo = A.tempo :=
  congrArg Card.tempo b.top

lemma Last.le (b : A.Last j) (a : A.Anchor i) : i.card ≤ j.card := by
  rw [b.top]
  exact A.act.under.valid.le_last a.mem

lemma Last.earlier (a : B.Last i) (t : x.P.Thin G K) : (B.earlier t).Last i :=
  ⟨⟨a.fit.earlier t,a.mem,a.agree⟩,a.top⟩

lemma Anchor.extend (a : A.Anchor i) {B : x.Spot G} (w : A.Weaves B) :
    B.Anchor i :=
  ⟨a.fit, w.deck a.mem, (a.weaves.series w).agree⟩

end Spot

lemma last_stop (t : x.P.Thin G x.ambient) (f : x.Fits G i) : (x.stop t f).Last i :=
  ⟨⟨f,Finset.mem_singleton_self _,(Theme.agree_equivalence _).refl _⟩,
   (Finset.mem_singleton.mp (x.stop t f).last_mem).symm⟩

variable [Serre.Available.{0}] [W.Installed]

namespace Open
variable (p : x.Open)
include p

lemma age (A : x.Spot G) :
    x.years.Age frame ((x.P.plate x.P.pol).buttons x.width) x.P.degree A.d G A.m :=
  p.dawn.age A.act.under A.act.ok A.act.ne A.act.covers

lemma aug (w : A.Weaves B) :
    Theme.Records.Augment frame G A.m K B.m 1 :=
  A.act.ok.augments B.act.ok B.act.under.valid w.thin.sub w.thin.slots w.deck w.agree one_pos
    (.of_factors (p.dawn.flux A.act.under B.act.under w.deck))

lemma ground (t : x.P.Thin G x.ambient) :
    x.years.Ground (U := frame) ⊤ ((x.P.plate x.P.pol).buttons x.width)
      x.P.degree (x.P.target Index) G x.P.face :=
  ⟨p.dawn.sunrise ⊤, x.ne t, t.sub.trans x.sub⟩

lemma tracks [Theme.GrowLaw] [BareLaw] (t : x.P.Thin G x.ambient) :
    (bareDepot _ x.mode).Tracks (U := frame) x.years ⊤ (x.P.target Index) G x.P.face :=
  (p.ground t).tracks (bareLaw _ _).toBasicLaw

lemma across [Theme.GrowLaw] [BareLaw] (t : x.P.Thin G K) (s : x.P.Thin K x.ambient)
    (f : x.Fits K i) (g : x.Fits K j) (h : i.tempo ≤ j.tempo) :
    CommSq (x.enter G K i) (x.walk G i j) (x.walk K i j) (x.enter G K j) :=
  (p.ground s).walk_enter (bareLaw _ _).toBasicLaw t.sub (x.ne (t.series s)) t.slots f g h
    (p.admits t (x.stop s g))

lemma id [BareLaw] (A : x.Spot G) : A.next A = 𝟙 _ :=
  (bareLaw _ x.mode).base.enter_id (p.age A).grown

variable [DayLaw]

lemma admission (w : A.Weaves B) :
    x.showstage.Admission x.mode G A.m K B.m 1 :=
  ⟨(p.age A).sale _ (p.age B) (p.aug w),p.admits w.thin B⟩

lemma iso {B : x.Spot G} (w : A.Weaves B) (e : B.tempo ≤ A.tempo) :
    IsIso (A.next B) :=
  (p.age A).incl_iso _ (p.age B) (p.aug w) w.deck
    ⟨_, A.last_mem, fun _ m => (B.act.under.valid.le_last m).1.trans e⟩

lemma last_iso (a : A.Last i) : IsIso (A.incl i) :=
  by
    have t := p.iso a.weaves (a.tempo.symm.trans (last_stop A.thin a.fit).tempo).le
    exact t

variable [BookLaw] [SealLaw]

lemma comp (a : A.Weaves B) (b : B.Weaves C) :
    A.next B ≫ B.next C = A.next C :=
  (p.admission a).comp (p.admission b) (p.admits (a.thin.series b.thin) C)

lemma incl_next (a : A.Anchor i) {B : x.Spot G} (w : A.Weaves B) :
    A.incl i ≫ A.next B = B.incl i :=
  by
    have t := p.comp a.weaves w
    exact t

lemma enter_comp (a : x.P.Thin G K) (b : x.P.Thin K x.ambient)
    (f : x.Fits x.ambient i) :
    x.enter G K i ≫ x.enter K x.ambient i = x.enter G x.ambient i :=
  by
    have t := p.comp (Spot.from_earlier _ a) ((x.stop (.self ..) f).from_earlier b)
    exact t

lemma enter_incl (t : x.P.Thin G K) (b : B.Last i) :
    x.enter G K i ≫ B.incl i = (B.earlier t).incl i ≫ (B.earlier t).next B :=
  (p.comp (Spot.from_earlier _ t) b.weaves).trans
    (p.comp (b.earlier t).weaves (B.from_earlier t)).symm

end Open
end Concourse
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
