module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Trades
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Attractive
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.AbbeyLaw

/-!
# A station's local market

Supply of unary and exchange results, allowing mask patches.

* Either side, **without adding** the mixed `Serves` hypothesis: at a
  site and a cleared pulse there is unary backing. Maker charges
  there get `Laud` (for use with Abbey) and
  `Attractive` (thus `Deal.CQuotes` on fitting bands at prices in the tube).
* Where the station serves (so has mixed credentials) and both
  sides admit clear pulses, `TradesAt` for each clear X pulse (in
  an up mode). In particular, exchange on a mask within the patch,
  for Maker (with nonzero scale) against lit Y charge, with thrift
  and reading hypotheses.
* With the same station credentials, for Y charges satisfying both
  thrift conditions, there's a bound after scaling for Y `Glacier.Quote`
  values at sufficiently large indices, across **all** clear Y pulses
  (not claimed uniform over Y charges or appointments).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter Pair
open ArithmeticIntersections Arith Supply Solo Pair.Illum Exchange Exchange.Glacier

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}] [Serre.Available.{0}] [DG.Db.Law] [VelocityKit.{0}]

structure LocalMarket (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop where
  backed {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse} (b : Bool) :
    H.Site D r → H.Clear D r b p →
    (H.P.seat.lights p.o I).Backed U ((H.θ.site H.t).side b) H.a H.recd
      (H.P.seat.dials I) (fun _ => S.clock.totalDim)
  loft {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse} :
    H.Site D r → H.Clear D r true p →
    ∃ rate, H.p.Loft H.F p.o H.a rate
  laud {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse}
      {c : Seal.Mode} {v : ℝ} {χ : (H.p.chapel H.F H.i c).C.Obj → ℂ} :
    H.Site D r → H.Clear D r true p →
    Maker (H.P.seat.lights p.o I) U H.F H.a H.recd c H.m v χ →
    H.p.Laud H.F H.i c χ
  attractive {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse}
      {c : Seal.Mode} {e : H.spool} {x : H.X c e}
      {v : ℝ} {χ : x.hall.cat → ℂ} :
    H.Site D r → H.Clear D r true p →
    Maker (H.P.seat.lights p.o I) U H.F H.a H.recd c H.m v χ →
    Attractive H.bank x χ
  laudY {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse}
      {c : Seal.Mode} {v : ℝ} {χ : (H.p.chapel H.G H.i c).C.Obj → ℂ} :
    H.Site D r → H.Clear D r false p →
    Maker (H.P.seat.lights p.o I) U H.G H.a H.recd c H.m v χ →
    H.p.Laud H.G H.i c χ
  attractiveY {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse}
      {c : Seal.Mode} {e : H.spool} {y : H.Y c e}
      {v : ℝ} {χ : y.hall.cat → ℂ} :
    H.Site D r → H.Clear D r false p →
    Maker (H.P.seat.lights p.o I) U H.G H.a H.recd c H.m v χ →
    Attractive H.bank y χ
  trades {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse}
      {c : Seal.Mode} {C : Worth.Patch S} :
    H.Serves D r C → c.up → H.Clear D r true p → (∃ q, H.Clear D r false q) →
    H.TradesAt D r c p C.area C.Allows
  uniform {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse}
      {c : Seal.Mode} {C : Worth.Patch S} :
    H.Serves D r C → c.up → H.Clear D r true p → (∃ q, H.Clear D r false q) →
    ∀ {e : H.spool} (y : H.Y c e) {ψ : y.hall.cat → ℂ},
    IsCharge (cr ψ) → IsCharge (ci ψ) →
    Thrift y.O.venue.P H.m (cr ψ) → Thrift y.O.venue.P H.m (ci ψ) →
    0 < H.m ∧ ∃ C : ℝ, ∀ᶠ s : ℚ in atTop, ∀ q : H.Pulse, H.Clear D r false q →
      ∀ u, Quote (H.P.seat.lights q.o I) U H.G H.a H.recd c y.O.root ψ s u →
        ‖u / (s : ℂ)^H.m‖ ≤ C

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
