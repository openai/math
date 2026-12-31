module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Airship
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Soar.Drum
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.LowSaleAPI

/-! Two dials through a flight. Joint pulse through a dynamic gate. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas
open _root_.CategoryTheory
open Wharf

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J M : Type} {F G : Face} {d : Bool}
variable {x : Ceiling K I M F G} {y : Ceiling K J M F G}

namespace Soar

variable {c : Soar x y d}
variable {σ : Type} [Fintype σ] {D : σ → ℕ} {a : Lab.Stencil σ F}
variable {E : Unit → ℕ} {b : Lab.Stencil Unit G}
variable {j : LensDial c.staticP D a} {l : LensDial c.dynP E b}
variable (w : Drum j l)

theorem exactL (c : Soar x y d) : c.leg.left.Exact :=
  c.plug.flash.left_scales.exact
theorem exactR (c : Soar x y d) : c.leg.right.Exact :=
  (Flash.right_scales c.π y.w.lot.H).exact

section
variable (j l)

abbrev score : x.w.Score (atTop (α := Unit → ℚ)) where
  stamp := j.left
  stamp' := l.left
  tick := l.src.tick
  ok f := visa c.r.yrs x.U G x.m true f

abbrev partner : y.w.Score (atTop (α := Unit → ℚ)) where
  stamp := j.right
  stamp' := l.right
  tick := l.tgt.tick
  ok f := visa c.r'.yrs y.U G y.m true f

abbrev flute := (score j l).flute c.leg.left
abbrev flute' := (partner j l).flute c.leg.right

end

namespace Drum

abbrev westSet : c.r.Set (score j l) c.leg.left where
  pair := w.west.pair
  board := tuned_boards c.r.e (c.leg.pole l) true
  ok := c.exactL

abbrev eastSet : c.r'.Set (partner j l) c.leg.right where
  pair := w.east.pair
  board := tuned_boards c.r'.e (c.leg.echo l) true
  ok := c.exactR

abbrev play : Airship c.P (atTop (α := Unit → ℚ)) where
  plug := c.plug
  X := w.westSet.buoy
  Y := w.eastSet.buoy
  gate := ⟨fun {_ _} => (c.leg.beat l w.transmit w.kite w.kite') _ _⟩
  band := w.band
  stamp := w.web.stamp
  tick i := w.web.tick (Probe.bundle E i)

end Drum

open ArithmeticShtukas.Galley
variable [GeneralizedBooleanAlgebra M]

variable (c) in
structure Ready : Prop where
  xOk : x.w.Sound
  yOk : y.w.Sound
  cross : Tide.Cross c.plug x.b.wide x.r y.r
  rich : RichAux x.w.lot
  closed : ∀ᶠ i in x.U.f, ∀ e, (c.P.scope.foot i e).lens.Closed
  issues : ∀ᶠ i in x.U.f, ∀ e, (c.P.scope.foot i e).lens.Issues (c.r.sale i) c.r'.sale

theorem Ready.playable [LowSaleAPI] (g : Ready c) : w.play.Ready where
  admits _ := c.rises
  rich := g.rich
  bank := c.r.bank
  sale z := LowSaleAPI.lowSale z g.closed g.issues
  tuned {v} u _ i h :=
    Gate.can u (c.rises u)
      (LensLeg.Chime.hear (g := c.leg) (l := l) (z := w.transmit) (k := w.kite) (k' := w.kite')
        ⟨v,c.r.e.valid.mpr u⟩ i h)
  cross := g.cross
  count := g.xOk.count
  count' := g.yOk.count
