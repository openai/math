module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Bud
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Admission
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
public import OAI.NumberTheory.Langlands.ChargePull

/-!
# Buying on an earlier face

Seller computes with the large-season chamber, authorized by `H.Serves`.
Buyer wants the calculation **on the chambers of a previous station**.
Here is a license for doing so (interface).

* Even on the earlier chambers the deal plays.
* Can retain `Serves` itself if the narrower geometry still has
  the rainbow.
* The pairing agrees via the respective entries (under admission
  and quote auspices). For the intended use, earn these admissions
  via nominal incidence and pricing; earn that admitted entries are
  isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Single Pair DG _root_.CategoryTheory

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S}

namespace Station

variable {I : Type} {U : UFrame I} (H : Station W U)

variable (D : Daylight S) (r : Wall.Reservoir)

abbrev petalEntry (c : Seal.Mode) (A B : Face) :=
  (H.star.years I).next U c A H.recd B H.recd

structure Visa (c : Seal.Mode) (A B : Face) : Prop where
  admits : ((H.star.years I).stage U).Admits c A B H.recd
  iso : IsIso (H.petalEntry c A B)

structure Incidence (C : Worth.Patch S) : Prop where
  inert : H.star.W.Inert
  age {A : Face} : A.Nonempty → A ⊆ H.θ.pair.face →
    (H.star.years I).Age U (H.P.seat.dials I)
      (fun _ => S.clock.totalDim) {H.i.card} A H.recd
  booked {G F : Face} (R : Rose H.θ G F) :
    H.P.Booked H.t H.θ 1 U {H.i.card} H.recd H.r →
      H.P.Booked H.t R.tune 1 U {H.i.card} H.recd H.r
  serves {G F : Face} (R : Rose H.θ G F) :
    Sponge.Rainbow H.t R.tune → (H.bud R).Serves D r C
  x {c : Seal.Mode} (up : c.up) {G F} (R : Rose H.θ G F) (e : H.spool) :
    Nonempty ((H.bud R).X c e)
  y {c : Seal.Mode} (up : c.up) {G F} (R : Rose H.θ G F) (e : H.spool) :
    Nonempty ((H.bud R).Y c e)
  plays {c : Seal.Mode} (up : c.up) {G F} (R : Rose H.θ G F) {e : H.spool}
    (y : (H.bud R).Y c e) (x : (H.bud R).X c e) :
    ((H.bud R).dealAt C.area y x).Plays H.bank
  color {c : Seal.Mode} (up : c.up) {G F} (R : Rose H.θ G F)
    (vy : H.Visa c G H.G) (vx : H.Visa c F H.F)
    {e : H.spool} (y : H.Y c e) (x : H.X c e)
    (y' : (H.bud R).Y c e) (x' : (H.bud R).X c e)
    {ψ χ} (hy : Deal.Lit H.bank y.hall ψ) (hx : Deal.Lit H.bank x.hall χ)
    (hy' : Deal.Lit H.bank y'.hall ((H.petalEntry c G H.G).pull ψ))
    (hx' : Deal.Lit H.bank x'.hall ((H.petalEntry c F H.F).pull χ)) (z) :
    (H.dealAt C.area y x).color H.bank z ψ χ =
      ((H.bud R).dealAt C.area y' x').color H.bank z
        ((H.petalEntry c G H.G).pull ψ) ((H.petalEntry c F H.F).pull χ)

end Station

structure Vase (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop where
  incidence {I : Type} {U : UFrame I} {H : Station W U} {C : Worth.Patch S} :
    H.Serves D r C → H.Incidence D r C

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
