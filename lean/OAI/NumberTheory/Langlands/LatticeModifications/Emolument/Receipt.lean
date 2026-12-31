module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Act
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Paycheck

/-!
# Bare receipts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory.Langlands

open _root_.Filter

open Author

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable {b : Album x U} {a : b.Snap}

open PIT

variable [Serre.Available.{0}]

variable [LocalCore C] [SemTensor C] [TailTensor C]

abbrev bare (z : a.Photo) :=
  b.run.years.scene U z.g a.m

/-- Receipt on any mint over the paid room heart; including the original passbook.

Thus in particular feeding a `Passbook.Booth`: in each case
Ready & Staffed are stated directly, Valid & SoldAt come from
`any` → `Paycheck.reprints`.
-/
structure Receipted (patch : Legend.Patch l) (z : a.Photo) (X)
    : Prop extends Activated patch z X where
  ready : (bare z).Ready
  staffed (m) : ((bare z).sec m).Staffed
  year : (berth z X).mint.Good 1
  passbook : (z.deposit X).passbook =
    (berth z X).logOver (A := bare z) (z.deposit X).door (berth z X).mint sends.feasible
  any {Y} (y : Y.Good 1) (m) :
    Paycheck (berth z X) (A := bare z) (z.deposit X).door Y
      (shop.candor y).priced.feasible m S.clock.totalDim

variable {patch : Legend.Patch l} {z : a.Photo} {X : z.B.A.Rig}

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

theorem Activated.receipts_of [BookLaw] [SealLaw] [MintLaw] [Teller.ImprintLaw]
    (h : Activated patch z X)
    (ready : (bare z).Ready) (staffed : ∀ m, ((bare z).sec m).Staffed) :
    Receipted patch z X where
  toActivated := h
  ready := ready
  staffed := staffed
  year := (Heart.master _).toGood
  passbook := h.sends.passbook
  any y m := h.shop.paycheck ready y
    (Teller.ImprintLaw.imprinted ready h.served.on_ h.served.paid
      (h.sends.valid m) (h.sends.sold m) y).reprints

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
