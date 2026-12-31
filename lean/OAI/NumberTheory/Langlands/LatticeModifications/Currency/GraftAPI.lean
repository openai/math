module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Spread.Place
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose.Implant

/-!
# Grafting posed measurements

`Readout` specifies the pairing value as readings at the exact operands.
`Actual` certifies this against accounts, with their goodness conditions.
`Pose` describes operands with customer gauges and their measurement station.
`Canonical` and `Implant` relate these to direct hall usage and sparse mint
usage, respectively. These files and `Place` supply all the claims up to
moving the measurement itself.

Here is the API that moves the measurement.

Suppose the customer is buying measurements in venue w.
A first step towards meeting the demand might be an existing
price calculation for a seemingly *different* setting v: e.g.,
different models or a further expansion after w.
Instantiate the interface on both sides of the proposed measurement:
for the two venues brought to the table by the customer, present
corresponding venues with spreads (in direction v → w).
A spread matches observations through transport of the source
category, and it matches the wires up to active gauges. This
allows us to **place the customer grids** at the other venues,
keeping the literal wires and kernels. We transfer along such
placements, assuming the price display condition stated here:

1. The customer's quotations can be used at the other venues.
2. Then any readings achieved at those venues for these grids and
   wires can be taken back to the customer (worked out at the very
   stations on which the customer was quoting).

Use `Localize` to compile posed measurement into mint usage when
that's needed (also to get station validity).
This isn't about how one obtains quote or credit warranties at a
customer pose, or obtains posed measurements from particular width
grids; see the clients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

universe u

class GraftAPI : Prop where
  place_quotes {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    [Tensor R] [Abel R] [Measured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {v w : Venue.{u} d r} {go : AF v.cat.ac w.cat.ac} {t : Tax R S}
    (p : Spread v w go) (P : Price v.cat) (x : Pose t w) (hp : P.Display x.price go.untri)
    {bank : Bank R} {χ : w.cat → ℝ} {K : ℝ} (h : Quotes bank x.station χ K) :
    Quotes bank (p.place P x).station (χ ∘ go.untri.obj) K
  place_read {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    [Tensor R] [Abel R] [Measured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {v w : Venue.{u} d r} {go : AF v.cat.ac w.cat.ac} {t : Tax R S}
    (p : Spread v w go) (P : Price v.cat) (x : Pose t w)
    {v' w' : Venue.{u} d r} {go' : AF v'.cat.ac w'.cat.ac}
    (q : Spread v' w' go') (Q : Price v'.cat) (y : Pose t w')
    (hp : P.Display x.price go.untri) (hq : Q.Display y.price go'.untri)
    {M : Type} [GeneralizedBooleanAlgebra M] {k : Imprint x.wire y.wire M}
    {bank : Bank R} {Ω : M} {χ : w.cat → ℝ} {ψ : w'.cat → ℝ} {z : ℝ}
    (h : Reading (p.place P x).station (q.place Q y).station k bank Ω
      (χ ∘ go.untri.obj) (ψ ∘ go'.untri.obj) z) :
    Reading x.station y.station k bank Ω χ ψ z

namespace Spread

variable {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    [Tensor R] [Abel R] [Measured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}

variable {v w : Venue.{u} d r} {go : AF v.cat.ac w.cat.ac} {t : Tax R S}
    (p : Spread v w go) (P : Price v.cat) (x : Pose t w)

variable [GraftAPI.{u}] {bank : Bank R}

lemma place_quoted (hp : P.Display x.price go.untri)
    {χ : w.cat → ℝ} (h : x.Quoted bank χ) :
    (p.place P x).Quoted bank (χ ∘ go.untri.obj) :=
  h.imp fun _ => GraftAPI.place_quotes p P x hp

lemma place_cquoted (hp : P.Display x.price go.untri)
    {χ : w.cat → ℂ} (h : x.CQuoted bank χ) :
    (p.place P x).CQuoted bank (χ ∘ go.untri.obj) :=
  ⟨p.place_quoted P x hp h.1, p.place_quoted P x hp h.2⟩

variable {v' w' : Venue.{u} d r} {go' : AF v'.cat.ac w'.cat.ac}
    (q : Spread v' w' go') (Q : Price v'.cat) (y : Pose t w')
    {M : Type} {k : Imprint x.wire y.wire M}


theorem place_color [GeneralizedBooleanAlgebra M]
    (hp : P.Display x.price go.untri) (hq : Q.Display y.price go'.untri)
    {Ω : M} {χ : w.cat → ℂ} {ψ : w'.cat → ℂ} {z : ℂ}
    (h : ColorReading (p.place P x).station (q.place Q y).station k bank Ω
      (χ ∘ go.untri.obj) (ψ ∘ go'.untri.obj) z) :
    ColorReading x.station y.station k bank Ω χ ψ z := by
  obtain ⟨_,_,_,_,a,b,c,d,e⟩ := h
  exact ⟨_,_,_,_,
    GraftAPI.place_read p P x q Q y hp hq a,
    GraftAPI.place_read p P x q Q y hp hq b,
    GraftAPI.place_read p P x q Q y hp hq c,
    GraftAPI.place_read p P x q Q y hp hq d,e⟩

end Spread
end OAI.NumberTheory.Langlands.LatticeModifications.Currency
