module

public import OAI.NumberTheory.Langlands.LatticeModifications.Switchgear
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch.ClearTack
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Breeze
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast

/-! # Filmbacks of the clear and office readers -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open _root_.CategoryTheory DG Punch

variable {I D ι T : Type} [AddCommGroup D] [SmallCategory T]
    {M : Machine I} {B : Playbill M D ι} {G : Graph}

variable [Serre.Available.{0}] {X : Punch B G T} {a b : Stamp M}

namespace Playbill

variable {n : ℕ}

omit [Serre.Available] in
theorem Stocked.taut (s : B.Stocked n) (pad : 0 ≤ B.edict.st.pad)
    (h : X.ruler.Runs B.edict) : X.Taut :=
  ⟨s.toSetup,h,pad,s.basic.heading⟩

namespace ClearView

variable {v : Viewer M} (c : B.ClearView v)
include c

omit [AddCommGroup D] in
theorem glass : v.ClearGlass := ⟨c.dark,c.factor⟩

omit [AddCommGroup D] in
theorem bounded {p} (h : Valuable B.edict.st B.edict.head p) :
    v.Bounded B.edict.st p.box :=
  (c.glass.path.finite_obj_iff B.edict.st.U (v.obj p.box)).mpr (c.capped p h)

def film : B.Film v :=
  (c.glass.filmback _ (P := Valuable B.edict.st B.edict.head) c.bounded).rename c.reader

omit [AddCommGroup D] in
theorem hi {p} (h : Valuable B.edict.st B.edict.head p) :
    (c.film.sq h).hi = ⊤ := by
  rw [film,Filmback.rename_hi]
  exact c.glass.hi ..

omit [AddCommGroup D] in
theorem lo {p} (h : Valuable B.edict.st B.edict.head p) :
    (c.film.sq h).lo = ⊥ := by
  rw [film,Filmback.rename_lo]
  exact c.glass.lo ..

theorem admits (ha : X.Good a) : X.Admits c.film ha := by
  intro _ _ _ _ _
  rw [Filmback.Reads,carries_cuts,c.hi,c.hi,c.lo,c.lo,Mor.push_bot]
  exact ⟨le_rfl,le_top⟩

omit [AddCommGroup D] in
theorem exposes {R : AirRelay B.edict.st v.lamp} {p q}
    (hp : Valuable B.edict.st B.edict.head p) (hq : Valuable B.edict.st B.edict.head q)
    (e : Filmback.Across v R p.box q.box) :
    c.film.Exposes hp hq e where
  lo := by rw [c.lo,c.lo, AF.sub_bot,Mor.push_bot]
  hi := by rw [c.hi,c.hi, AF.sub_top,Mor.push_top]; exact e.hom_epic.range

theorem lands {w : Kite M a b} (z : X.Tacks v w)
    (ha : X.Good a) (hb : X.Good b) :
    z.Lands c.film ha hb :=
  fun _ => c.exposes _ _ _

theorem loft (t : X.Taut) {w : Kite M a b} {r r'}
    (p : X.placed a r) (q : X.placed b r')
    (k : w.OpenSky B.edict.st v.lamp B.outer) : X.Loft v w :=
  ⟨t.tacks p q k,t.setup,t.ruler,c.glass,fun {x} hx => c.bounded (p := x.plate a) (t.good p hx)⟩

end ClearView


structure Posted (B : Playbill M D ι) (o : Office M D) : Prop where
  laws : o.Laws B.edict
  reader : B.reader = o.reader B.edict.st.U

variable {o : Office M D}

theorem Sent.posted (s : B.Sent o) : B.Posted o := ⟨s.laws,s.reader⟩

namespace Posted

variable (c : B.Posted o)

def film : B.Film o.toViewer :=
  (o.filmback _ c.laws.rules).rename c.reader

theorem hi {p} (h : Valuable B.edict.st B.edict.head p) :
    (c.film.sq h).hi = o.airRoom B.edict.st p false := by
  rw [film,Filmback.rename_hi]
  exact (o.monitor _ c.laws.rules).hi h

theorem lo {p} (h : Valuable B.edict.st B.edict.head p) :
    (c.film.sq h).lo = o.airRoom B.edict.st p true := by
  rw [film,Filmback.rename_lo]
  exact (o.monitor _ c.laws.rules).lo h

theorem reads_iff {p q} (hp : Valuable B.edict.st B.edict.head p)
    (hq : Valuable B.edict.st B.edict.head q) (f : MX M p.box q.box) :
    c.film.Reads hp hq f ↔ (o.lease B.edict.st).pass false p q f := by
  rw [film,rename_reads]
  exact Office.monitor_carries _ o c.laws.rules hp hq f


theorem leased (ha : X.Good a) (z : X.Admits c.film ha) :
    (X.abacus a).Leased B X.seeds o where
  nav i _ _ f h k := by
    have e := z (.nav i f) (Wire.l h) (Wire.l k)
    exact (c.reads_iff _ _ _).mp e
  stroke e t h k := by
    have m := z (.stroke e t) (Wire.l h) (Wire.l k)
    exact (c.reads_iff _ _ _).mp m

theorem admits [CastLaw] (s : B.Stocked n)
    (r : X.ruler.Runs B.edict) (ha : X.Good B.stamp) :
    X.Admits c.film ha := by
  intro x y e hx hy
  rw [c.reads_iff]
  have p : B.roll.live (X.seeds.obj x.i) (X.ruler.packet _ r.accepts x.t) :=
    (x.live_iff B.stamp).mpr hx
  have q : B.roll.live (X.seeds.obj y.i) (X.ruler.packet _ r.accepts y.t) :=
    (y.live_iff B.stamp).mpr hy
  have v := c.laws.valid.toAdmits
  cases e with
  | nav i f => exact s.toSetup.pass_packet v p q (r.go f)
  | stroke e t => exact s.cast.pass v (X.seeds.map e) _ p q


theorem exposes {R : AirRelay B.edict.st o.lamp} {p q}
    (hp : Valuable B.edict.st B.edict.head p) (hq : Valuable B.edict.st B.edict.head q)
    (e : Filmback.Across o.toViewer R p.box q.box)
    (square : ∀ k, e.hom.push (R.af.sub (o.airRoom B.edict.st p k)) = o.airRoom B.edict.st q k) :
    c.film.Exposes hp hq e where
  lo := by rw [c.lo,c.lo,square]
  hi := by rw [c.hi,c.hi,square]

variable (t : X.Taut) {w : Kite M a b} {r r' : ℝ}
    (p : X.placed a r) (q : X.placed b r') (k : w.Sepia o B.edict B.outer)

theorem lands :
    (t.tacks (v := o.toViewer) p q k.toOpenSky).Lands c.film (t.good p) (t.good q) := by
  intro x hx
  refine c.exposes _ _ _ (fun i => ?_)
  change Mor.push _ ((AF.id _).sub _) = _
  rw [AF.id_sub]
  exact t.paint c.laws.rules p q k hx i


end Posted
end Playbill
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-! Special case: switching on the entire packet tester. -/

open _root_.CategoryTheory DG

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}

namespace Edict
variable (e : Edict M D ι)

def rulerAll : Ruler M D e.Packet where
  reel :=
    { packet := fun p => p.val.box
      map := fun f => e.program.rep f }
  tag p := p.val.tag

theorem rulerAll_runs : e.rulerAll.Runs e where
  accepts p := p.ok
  go f := e.program.go_rep f
  id _ := e.program.arrow_rep _
  comp f g := by
    change e.program.arrow _ _ (e.program.rep (f ≫ g)) =
      e.program.arrow _ _ (e.program.rep f) ≫ e.program.arrow _ _ (e.program.rep g)
    simp only [Program.arrow_rep]

end Edict

namespace Playbill

variable (B : Playbill M D ι)

def panAll : Punch B B.seeds B.edict.Packet :=
  ⟨⟨id, fun e => e⟩,B.edict.rulerAll⟩

theorem panAll_roll : B.panAll.roll B.stamp = B.roll := rfl

theorem panAll_taut (s : B.Setup) (pad : 0 ≤ B.edict.st.pad)
    (h : B.edict.head.Valid B.edict.st.F) : B.panAll.Taut :=
  ⟨s,B.edict.rulerAll_runs,pad,h⟩


theorem panAll_placed (s : B.Setup) {a} (x : Stamp.Final a B.edict.st) :
    B.panAll.placed a 1 := by
  refine ⟨one_pos,x.1.scaled,fun p => ?_,fun v => ?_⟩
  · have q : B.edict.loom.OK _ := p.ok
    exact x.2 _ q.allowed q.usage.spare
  · exact x.2 _ (s.parcel v).allowed (s.parcel v).usage.spare

end Playbill
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
