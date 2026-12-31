module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Trades
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Stairs

/-!
# Trades on the stationary marketplace

The marketplace API applies at every open station in the
deployment. Ask for a cleared pulse on the X side; and some
clearance on Y side.
Then:
* Supplies of stars and billing
* Playability of any deal
* Exchange for X-maker against a lit Y-charge,
  with scaling bound on the Y side

`Marketplace` here is just the statement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [Reamp.{0}] [Serre.Available.{0}] [DG.Db.Law] [VelocityKit.{0}]

structure Marketplace (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop where
  loft {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse} :
    H.Open D r → H.Clear D r true p →
    ∃ rate, H.p.Loft H.F p.o H.a rate
  trades {I : Type} {U : UFrame I} {H : Station W U} {p : H.Pulse}
      {c : Seal.Mode} :
    H.Open D r → c.up → H.Clear D r true p → (∃ q, H.Clear D r false q) →
    H.Trades D r c p
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
