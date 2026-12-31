module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeerPath
public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GearLamp

/-! # Gauge Peer: switch supply -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeer

open _root_.CategoryTheory DG Emission Supply PIT PIT.Upper FullTest Touchdown

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable (g : StarFinder f U F m c)
local notation "X" => f.bare U F m c

abbrev port (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) : Bonus.Port f.K (f.S.theme I) :=
  ⟨f.years I,U,F,m⟩

local notation "P" => port f U F m

abbrev ink : Mint (P).heart :=
  g.focus.gauge.ink

abbrev sight : (P).bill.studio.Sightline F.cone c (ink g) :=
  g.focus.ready.chart

abbrev spool (p : (X).Token) :=
  Gear.studio (P).bill.studio F.cone c (ink g) p

structure Desk (s : ℕ → ℕ) (d : Deck U) : Prop where
  free : (stock (P) FullTest.free).Arsenal s
  last : (stock (P) (Last d)).Arsenal s
  light : (ink g).Good 1
  gel {p q : (X).Token} (e : imageAt p ≅ imageAt q) :
    (spool g p).Gel (spool g q) (g.focus.distance e)
  sunlet (t : Card U) (h : d = {t}) {w} (v : (X).edict.Sunlet w 0) :
    Last d (addr v.packet)
  induced {π} (a : (stock (P) π).Arsenal s)
      {b : (X).Scope} (i j : b.Eye) (pi : π (addr i.p)) (pj : π (addr j.p)) (w : i.w = j.w) :
    ∃ r : g.Peers i j, r.Induced π

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GaugePeer
