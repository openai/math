module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil.Record
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Shutter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice

/-!
# Balance sheet

At a shutter, record every valuable sheet: all swarms live.
The yaw fee is intrinsic to the sheet, giving **both** cuts;
even lo comes from the fee itself via width shift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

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

variable (z : a.Photo) (X : z.B.A.Rig)

abbrev post := (z.till X).deposit.office
abbrev SheetAt := Sheet (watch z).machine.N (z.counter X).Yaw
abbrev head := (z.counter X).ledger.heading
abbrev valued (q : SheetAt z X) := Valuable (watch z).s₀ (head z X) q
abbrev room (q : SheetAt z X) := (post z X).airRoom (watch z).s₀ q
abbrev reading (q : SheetAt z X) := ((post z X).reader U).obj q

/-- The fee paid at a sheet. Both rooms and the cost of reading
are recorded together, including the earning prisms in air. -/
def Balance : Prop :=
  ∀ q : SheetAt z X, valued z X q →
    (post z X).Rules (watch z).s₀ q ∧
    (watch z).Recorded q.tag.width q.box (yFee z X q.tag.yaw)
      (room z X q false) (room z X q true) (len _ (reading z X q))

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
