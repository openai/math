module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Reads.Read
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Thrift
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway

/-!
# Trades at a station

`Trades`: for a fixed station and pulse,

* Supplies of stars and billing
* Playability of any deal
* Exchange for X-maker against a lit Y-charge,
  with scaling bound on the Y side

`TradesAt` generalizes the area prescription and limits which masks
need to be allowed in the exchange clause.

This is just the statement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open DG
open scoped Ac
open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis

section
variable [Serre.Available.{0}] [Db.Law]

def LitVenue {I : Type} {f : Starlight} {U : UFrame I}
    {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode}
    {wide : PIT.Qty → Prop} (x : Bare e F m c wide) : Prop :=
  ∃ z ∈ x.O.L.tube, ∃ (ι : Type) (_f : Finite ι) (dims : ι → ℕ)
    (p : Panel dims) (a : (x.lens.album x.scope).Band p) (b : Budget),
      a.Fits b (x.O.venue.P.price z) ∧
      (x.setup.booth a b (x.O.venue.P.price z)).Good

end

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [Db.Law]
variable [VelocityKit.{0}]

open Exchange.Glacier

namespace Station

variable {U : UFrame I} (H : Station W U)

structure TradesAt (D : Daylight S) (r : Wall.Reservoir)
    (c : Seal.Mode) (p : H.Pulse)
    (area : Anchor.Plaque S → ℝ) (Allows : Anchor.Plaque S → Prop) : Prop where
  spool : Nonempty H.spool
  x (e : H.spool) : Nonempty (H.X c e)
  y (e : H.spool) : Nonempty (H.Y c e)
  plays {e : H.spool} (y : H.Y c e) (x : H.X c e) :
    (H.dealAt area y x).Plays H.bank
  exchange {e : H.spool} (y : H.Y c e) (x : H.X c e)
    {v : ℝ} {χ : x.hall.cat → ℂ} {ψ : y.hall.cat → ℂ}
    (hv : v ≠ 0)
    (maker : Maker (H.P.seat.lights p.o I) U H.F H.a H.recd c H.m v χ)
    (lit : Deal.Lit H.bank y.hall ψ)
    (fee : Thrift y.O.venue.P H.m (cr ψ))
    (fee' : Thrift y.O.venue.P H.m (ci ψ))
    {Ω L} (reads : H.Reads D r p y ψ (-v) Ω L) (yes : Allows Ω) :
    Deal.Lit H.bank x.hall χ ∧
    (H.dealAt area y x).color H.bank Ω ψ χ =
      H.κ * ∫ g in (Ω : Set (Offset S.n k)), L g ∂(Offset.Haar S.n k S.b)
  canX {e : H.spool} (x : H.X c e) : LitVenue x
  canY {e : H.spool} (y : H.Y c e) : LitVenue y

abbrev Trades (D : Daylight S) (r : Wall.Reservoir)
    (c : Seal.Mode) (p : H.Pulse) :=
  H.TradesAt D r c p Anchor.area (fun _ => True)

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
