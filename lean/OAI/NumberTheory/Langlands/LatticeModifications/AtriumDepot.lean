module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.Low.Door.Knob
public import OAI.NumberTheory.Langlands.Opp
public import OAI.NumberTheory.Langlands.Lanes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater

/-! # The world equips its neutral wires with slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

structure Warehouse (S : FieldSetup F) extends Vestibule S where
  Ω : Type
  M0 : PackOn (Slots.book Ω) B.R.N
  foundry : Foundry toVestibule.bg S
  shop : foundry.Shop

namespace Warehouse
variable (W : Warehouse S)

abbrev store := Slots.store W.Ω
abbrev book := Slots.book W.Ω
abbrev M := W.M0.op
abbrev routes := Slots.routes W.Ω
abbrev seed := W.routes.place seedLane
abbrev test := W.routes.place testLane

end Warehouse

/-- The same slots in every actual deployment. -/
structure Palace (S : FieldSetup F) extends Atrium S, Warehouse S where
  highway (p : Nat.Primes) (e : (B.prime p).Eval) : (venue p e).A.S.Routes
  knobAll (p : Nat.Primes) (e : (B.prime p).Eval) :
    (venue p e).R.door.Knob (venue p e).emb M0
  brightAll (p : Nat.Primes) (e : (B.prime p).Eval) :
    (venue p e).R.Bright

end OAI.NumberTheory.Langlands.LatticeModifications
