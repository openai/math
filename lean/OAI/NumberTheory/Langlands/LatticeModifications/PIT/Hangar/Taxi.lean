module

public import OAI.NumberTheory.Langlands.LatticeModifications.Charter

/-! # Taxiing frames: transfer the two authorization predicates and change observer -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar

open scoped Ac
open _root_.CategoryTheory DG Punch

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

/-- Operations site. -/
structure Base (o : Office M D) (e : Edict M D ι) (r : Reader M D) : Prop
    extends Pilot o e r where
  guard : e.guard.Good e.st.U

variable {o : Office M D} {e : Edict M D ι} {r : Reader M D}

section
variable [Serre.Available.{0}] {p q p' q' : Sheet M.N D}
    {f : MX M p.box q.box}

theorem Ticketed.seq (s : Base o e r) {g}
    (a : Ticketed o e p q f) (b : Ticketed o e q p' g) :
    Ticketed o e p p' (f.seq g) :=
  ⟨a.source,b.target,a.clear.seq s.guard b.clear,
    (s.laws.rules a.source).pass_seq (s.laws.rules a.target) (s.laws.rules b.target) a.pass b.pass⟩

theorem ticket_iff (s : o.Laws e) (hp : Val e p) (hq : Val e q)
    (h : Clear e f) :
    Ticketed o e p q f ↔
      ∀ k, (o.airMap e.st f).push (o.airRoom e.st p k) ≤ o.airRoom e.st q k := by
  rw [← (s.rules hp).pass_false_iff (s.rules hq)]
  exact ⟨Ticketed.pass,fun z => ⟨hp,hq,h,z⟩⟩

theorem Hoist.ticket (s : o.Laws e) (hp : Val e p) (hq : Val e q)
    (h : Clear e f) (a : Hoist o e.st p q f) : Ticketed o e p q f :=
  (ticket_iff s hp hq h).mpr fun k => (a.room k).le

/-- Good leg at one cell. -/
structure Elevator (o : Office M D) (e : Edict M D ι) (r : Reader M D)
    (p q : Sheet M.N D) (f : MX M p.box q.box) : Prop where
  up : Hoist o e.st p q f
  permit : Ticketed o e p q f
  invert : (r.map p q f).IsIso

namespace Elevator

variable {u : MX M p.box p'.box} {v : MX M q.box q'.box} {g : MX M p'.box q'.box}
    (a : Elevator o e r p p' u) (b : Elevator o e r q q' v)
    (h : (f.seq v).Same e.st.U (u.seq g))
include a b h

theorem iff (s : o.Laws e) (hf : Clear e f) (hg : Clear e g) :
    Ticketed o e p q f ↔ Ticketed o e p' q' g := by
  rw [ticket_iff s a.permit.source b.permit.source hf,
    ticket_iff s a.permit.target b.permit.target hg]
  apply forall_congr' fun k => ?_
  rw [← b.up.lifts.monic.push_le_push, b.up.room, ← Mor.seq_push, ← Viewer.airMap_seq,
    Viewer.airMap_same _ _ h, Viewer.airMap_seq, Mor.seq_push, a.up.room]

theorem square (s : Base o e r)
    (fok : Ticketed o e p q f) (gok : Ticketed o e p' q' g) :
    r.map p q f ≫ₐ r.map q q' v = r.map p p' u ≫ₐ r.map p' q' g := by
  rw [← s.seq fok b.permit, ← s.seq a.permit gok]
  exact s.same (fok.seq s b.permit) (a.permit.seq s gok) h

end Elevator

end

/-! ## Horizontal arrays -/

variable {T : Type} [SmallCategory T]
    {B : Playbill M D ι} {G : Graph}

structure Apron (X : Punch B G T) where
  sheet : X.Dot → Sheet M.N D
  move : ∀ {x y}, X.Edge x y → MX M (sheet x).box (sheet y).box

variable {X : Punch B G T}

namespace Apron

variable (F F' : Apron X)

abbrev obj (x : X.Dot) := B.reader.obj (F.sheet x)
abbrev map {x y} (u : X.Edge x y) : Mor (F.obj x) (F.obj y) := B.reader.map _ _ (F.move u)

structure Change where
  iso {x} (h : Dot.Live x) : IsoA (F.obj x) (F'.obj x)
  natural {x y} (u : X.Edge x y) (hx : x.Live) (hy : y.Live) :
    F.map u ≫ₐ (iso hy).hom = (iso hx).hom ≫ₐ F'.map u

namespace Change
variable {F F'} {F'' : Apron X} (f : F.Change F')

def trans (g : F'.Change F'') : F.Change F'' where
  iso h := (f.iso h).trans (g.iso h)
  natural u hx hy := by
    change _ ≫ₐ (f.iso hy).hom ≫ₐ _ = ((f.iso hx).hom ≫ₐ _) ≫ₐ _
    rw [← Mor.seq_assoc, f.natural u hx hy, Mor.seq_assoc, Mor.seq_assoc, g.natural u hx hy]

def symm : F'.Change F where
  iso h := (f.iso h).symm
  natural u hx hy := by
    change _ ≫ₐ (f.iso hy).inv = (f.iso hx).inv ≫ₐ _
    rw [← (f.iso hx).hom_epic.cancel, ← Mor.seq_assoc, ← Mor.seq_assoc (f.iso hx).hom _ (F.map u),
      IsoA.hom_inv, Mor.aid_seq, ← f.natural u hx hy, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

end Change

def Allowed := ∀ {x y} (u : X.Edge x y), Clear B.edict (F.move u)

variable (o)

def Operates := ∀ {x y} (u : X.Edge x y), x.Live → y.Live →
  Ticketed o B.edict (F.sheet x) (F.sheet y) (F.move u)

/-- Taxi between aprons. -/
structure Taxi : Prop where
  runs : F.Operates o ↔ F'.Operates o
  ride : F.Operates o → Nonempty (F.Change F')

namespace Taxi
variable {o F F'} {F'' : Apron X} (a : Taxi o F F')
include a

theorem trans (b : Taxi o F' F'') : Taxi o F F'' where
  runs := a.runs.trans b.runs
  ride h := ⟨(a.ride h).some.trans (b.ride (a.runs.mp h)).some⟩

theorem symm : Taxi o F' F where
  runs := a.runs.symm
  ride h := ⟨(a.ride (a.runs.mpr h)).some.symm⟩

end Taxi

variable [Serre.Available.{0}] {o F F'}

theorem taxi (s : Base o B.edict B.reader)
    (c : F.Allowed) (c' : F'.Allowed)
    (z : ∀ x, MX M (F.sheet x).box (F'.sheet x).box)
    (sq : ∀ {x y} (u : X.Edge x y),
      ((F.move u).seq (z y)).Same B.edict.st.U ((z x).seq (F'.move u)))
    (lift : ∀ {x : X.Dot}, x.Live →
      Elevator o B.edict B.reader (F.sheet x) (F'.sheet x) (z x)) :
    Taxi o F F' := by
  have k : F.Operates o ↔ F'.Operates o := by
    unfold Operates
    apply forall_congr' fun x => forall_congr' fun y => forall_congr' fun u =>
      forall_congr' fun hx => forall_congr' fun hy => ?_
    exact (lift hx).iff (lift hy) (sq u) s.laws (c u) (c' u)
  refine ⟨k,fun h => ⟨⟨fun hx => (lift hx).invert.iso, ?_⟩⟩⟩
  intro x y u hx hy
  exact (lift hx).square (lift hy) (sq u) s (h u hx hy) (k.mp h u hx hy)

end Apron

def gate (X : Punch B G T) (a : Stamp M) : Apron X where
  sheet x := x.plate a
  move u := u.map a

variable {a b : Stamp M}

def Apron.Change.roll (c : (gate X a).Change (gate X b)) :
    (X.roll a).Match (X.roll b) where
  live {j t} h := (Dot.live_iff (X := X) ⟨j,t⟩ a).mpr (Wire.l h)
  iso _ _ h :=
    let i := c.iso (Wire.l h)
    ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩
  test x _ _ f h g := c.natural (.nav x f) (Wire.l h) (Wire.l g)
  edge e t h g := c.natural (.stroke e t) (Wire.l h) (Wire.l g)

theorem Apron.Taxi.roll (z : Taxi o (gate X a) (gate X b)) (r : Ready o X a) :
    Nonempty ((X.roll a).Match (X.roll b)) :=
  ⟨(z.ride fun u => r.auth u).some.roll⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar
