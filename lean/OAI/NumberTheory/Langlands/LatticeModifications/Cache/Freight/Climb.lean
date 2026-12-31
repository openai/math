module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.WetMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Tower
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.HornLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise

/-! One direction of a board. Through a rig tower; revised record and an inclusion leg on expanded dynamic rooms. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas
open _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I M : Type}
  {x : Wharf K I M} {d : Bool}

open Wharf Rig

structure Climb (x : Wharf K I M) (d : Bool) where
  r : x.Tower d
  m : x.S.Records
  recipe : Recipe x.U (x.yr.lamp m) M
  b : Atoll x.yr x.U m x.F x.G x.A x.B recipe x.lx x.ly
  α : house r.yrs x.U x.G x.m ⟶ house r.yrs x.U x.G m
  leg : InclLeg α

namespace Climb
variable (c : Climb x d)

abbrev n : x.Next := ⟨c.m,c.recipe,x.A,x.B,x.lx,x.ly,c.b⟩
abbrev y := c.n.y

abbrev r' : c.y.Tower d where
  gap := c.r.gap
  sale := c.r.sale
  room := c.r.room
  gapOk := c.r.gapOk
  roomOk := c.r.roomOk
  gap_le := c.r.gap_le
  via_le := c.r.via_le
  gap_sep := c.r.gap_sep
  sep := c.r.sep
  rises := c.r.rises
  airspace := c.r.airspace

abbrev stampL := (initL x).transfer c.n.rev
abbrev stampR := (initR x).transfer c.n.rev

abbrev Gust := Rising c.r'.toRig c.stampL c.stampR

structure Ready [GeneralizedBooleanAlgebra M] : Prop where
  left : x.Sound
  right : c.y.Sound
  face : c.y.b.face = x.b.face
  scale : c.stampL.Scaled (c.m.station x.U x.F) 1
  offers : c.y.b.Offers
  cross : Tide.RiseCross x.yr x.b.face x.m c.m x.b.wide x.r c.recipe

theorem kit : ∀ᶠ i in x.U.f, x.m.kit i ≤ c.m.kit i := c.leg.inc.kit

theorem cover : x.st.TwinCover x.M c.n.rev := c.leg.inc.covers

theorem rises {w} (g : x.Grow w) : c.y.Grow w :=
  c.r'.e.valid.mp (c.leg.inc.grown (c.r.e.valid.mpr g))

abbrev whistle (h : c.Gust) : Whistle c.r.yrs x.U x.G c.m c.stampR := h.kite

theorem whistles (h : c.Gust) : Whistle.ok (c.whistle h) := by
  unfold Whistle.ok
  -- exterior = complements
  change Kite.OpenSky _ _ _ (bill c.r'.yrs c.y.U c.y.G c.y.m).outer
  rw [c.r'.outer]
  exact h.sky

variable [GeneralizedBooleanAlgebra M] {c}

theorem Ready.spire (g : c.Ready) : c.n.Spire where
  kit := c.kit
  stamped := by
    obtain ⟨m,j⟩ := x.b.sync
    refine ⟨g.scale,c.leg.scaled,m,j.left,j.right,?_,j.word⟩
    change ∀ᶠ i in x.U.f, (m i).For c.y.b.face
    rw [g.face]
    exact j.joint

theorem Ready.gust (g : c.Ready) {mill : Kite.Mill} (m : mill.Wide) : Nonempty c.Gust :=
  Wharf.gust m g.right c.r'.toRig g.spire.stamped g.offers
