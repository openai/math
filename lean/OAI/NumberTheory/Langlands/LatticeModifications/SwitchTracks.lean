module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Breeze
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
public import OAI.NumberTheory.Langlands.LatticeModifications.Flywheel

/-! # Sources of sepia kites -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I D ι : Type} {M : Machine I} {s : Station I} {p : Lamps M}

theorem Tight.weaves {P : Plate p} {x}
    (h : Tight s x x P P) : P.Weaves s x :=
  fun _ _ a b _ _ => ⟨h a b _,h b a _⟩

namespace Kite

variable {K : Provider M} {a b : Stamp M} {w : Kite M a b} {r : Region M}

theorem Flies.openSky (h : Flies s p K) (e : Stamp.Balanced s a b)
    (g : BankZone s.U r) : (K a b r).OpenSky s p r :=
  ⟨h.support e g, h.firm e g⟩

theorem Blows.fords (h : w.Blows s p) {x} {P : Plate p} (t : Tight s x x P P)
    (fill : ∀ c, Draftable s x c → a.Fits s c → b.Fits s c →
      w.Rig fun f => (f.wr c).Fills s P P) : w.Fords s x P := by
  intro c d a b
  obtain ⟨i,j,k,l⟩ := h x c d a b
  obtain ⟨A,B,C,D⟩ := fill c d a b
  exact ⟨⟨t i.1 i.2.1 _,A⟩, ⟨t j.1 j.2.1 _,B⟩, ⟨t k.1 k.2.1 _,C⟩, ⟨t l.1 l.2.1 _,D⟩⟩

end Kite

variable [AddCommGroup D]
    {K : Kite.Provider M} {a b : Stamp M} {r : Region M}
    {o : Office M D} {e : Edict M D ι}

theorem Ward.sepia (w : Ward e.st o.duo e.head K)
    (bal : Stamp.Balanced e.st a b)
    (g : BankZone e.st.U r) : (K a b r).Sepia o e r where
  toOpenSky := w.flies.openSky bal g
  weaves l k := (w.protect (w.rates.zone l) k).tight.weaves
  fords l k :=
    let h := w.protect (w.rates.zone l) k
    (w.flies.openSky bal g).blows.fords h.tight (h.lifts _ _ _ bal g)

theorem Office.Fluent.sepia [OpenWater] (h : o.Fluent e.st e.head)
    (bal : Stamp.Balanced e.st a b) (g : BankZone e.st.U r) :
    (fleet.provider e.st M a b r).Sepia o e r :=
  (h.aboard.sail.ward _ _ h.heading h.regular.toRates h.regular.stretch).sepia bal g

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-! ## Closing the pathway between stamps -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open _root_.CategoryTheory DG Punch

variable {I D ι T : Type} [AddCommGroup D] [SmallCategory T]
    {M : Machine I} {B : Playbill M D ι} {G : Graph}
    [Serre.Available.{0}] {X : Punch B G T} {v : Viewer M}
    {a b : Stamp M} {k : B.Film v} {r : ℝ}

namespace Punch

structure Upkeep (X : Punch B G T) (k : B.Film v) : Prop extends X.Taut where
  full (i) : (v.lamp i).Full
  boost : k.Boosts
  admits (ha : X.Good B.stamp) : X.Admits k ha
  slide {a b : Stamp M} : Stamp.Balanced B.edict.st a b →
    ∀ {r} (p : X.placed a r) (q : X.placed b r),
      Nonempty (X.Wire k (Wire.still (B := B) v) (toTaut.good p) (toTaut.good q))

omit [Serre.Available] in
theorem Taut.stamp (t : X.Taut) : X.placed B.stamp 1 :=
  Abacus.placed_reset (a := X.abacus B.stamp) t.setup t.ruler.accepts _

theorem Upkeep.arrive [FlywheelFactory] (t : X.Upkeep k) (q : X.placed b r) :
    X.Admits k (t.toTaut.good q) ∧
      ∃ F, F.Scales r ∧ Nonempty ((X.abacus b).Switch B X.seeds F) := by
  have a := t.toTaut.stamp
  obtain ⟨E, u, sc, bal⟩ := Stamp.assist a.scaled q.scaled q.pos

  have p : X.placed (B.stamp.overdrive E) r := ⟨q.pos,sc,a.packet,a.seed⟩
  have z : Slipstream B.edict.st v E r := ⟨t.full,q.pos.le,u⟩
  obtain ⟨f⟩ := FlywheelFactory.makes X B.stamp E
  let w := f.wire z t.boost (t.toTaut.good a) (t.toTaut.good p)
  obtain ⟨F,sF,⟨m⟩⟩ := w.scaled (t.admits (t.toTaut.good a)) z.travel.scales
  have h : X.Admits k (t.toTaut.good p) := w.admits (t.admits (t.toTaut.good a))
  obtain ⟨w'⟩ := t.slide bal p q
  exact ⟨w'.admits h,F,sF,⟨m.trans (w'.shift h)⟩⟩

end Punch

namespace Playbill
variable {o : Office M D} {n : ℕ}

theorem ClearView.upkeep [OpenWater]
    (c : B.ClearView v) (t : X.Taut) (e : B.Exterior) :
    X.Upkeep c.film where
  toTaut := t
  full := c.aboard.full
  boost := c.boosts
  admits := c.admits
  slide bal _ p q :=
    let z := t.tacks (v := v) p q (c.aboard.sail.anchor.flies.openSky bal e)
    ⟨z.wire t.setup t.ruler (c.lands z (t.good p) (t.good q))⟩

theorem Sent.upkeep [OpenWater] [CastLaw]
    (c : B.Sent o) (t : X.Taut) (s : B.Stocked n) (e : B.Exterior) :
    X.Upkeep c.posted.film where
  toTaut := t
  full := c.fluent.aboard.full
  boost := c.posted.boosts
  admits := c.posted.admits s t.ruler
  slide bal _ p q :=
    ⟨Tacks.wire _ t.setup t.ruler (c.posted.lands t p q (c.fluent.sepia bal e))⟩

theorem Sent.lease [OpenWater] [CastLaw] [FlywheelFactory] (c : B.Sent o)
    (s : B.Stocked n) (e : B.Exterior)
    {a : Abacus M D T} (h : a.ruler.Runs B.edict)
    {f : G.Map B.seeds} (p : a.Placed B r f) :
    a.Leased B f o := by
  let X : Punch B G T := ⟨f,a.ruler⟩
  have t : X.Taut := s.taut c.fluent.aboard.pad h
  exact c.posted.leased (t.good (a := a.stamp) p) ((c.upkeep t s e).arrive p).1

end Playbill
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT

theorem switchgear [OpenWater] [CastLaw] [FlywheelFactory] : SwitchgearAPI where
  clearView c e s := by
    refine ⟨s,?_⟩
    intro T _ G a r f h p
    exact ((c.upkeep (X := ⟨f,a.ruler⟩) (s.toStocked.taut c.aboard.pad h) e).arrive
      (b := a.stamp) p).2
  sent c e s := by
    refine ⟨s,?_⟩
    intro T _ G a r f h p
    exact ((c.upkeep (X := ⟨f,a.ruler⟩) (s.toStocked.taut c.fluent.aboard.pad h) s.toStocked e).arrive
      (b := a.stamp) p).2
  leased c e s h p := c.lease s.toStocked e h p

end OAI.NumberTheory.Langlands.LatticeModifications
