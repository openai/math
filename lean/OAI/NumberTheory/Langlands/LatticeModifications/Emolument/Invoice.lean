module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Pay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Act

/-!
# Full invoice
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

open PIT

section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable {b : Album x U} {a : b.Snap}

variable [Serre.Available.{0}]

variable [LocalCore C] [SemTensor C] [TailTensor C]
  {patch : Legend.Patch l} {z : a.Photo} {X : z.B.A.Rig}

variable [Period.TillKit] [Teller.DepositLaw]
  [WagesLaw] [HarborCore] [OpenWater]
  [CastLaw] [CandorLaw] [ReliefAPI] [PayrollLaw]
  [Teller.Deposit.BillingLaw] [RotationLaw]

lemma Qualified.billed (h : Qualified patch z X) :
    Billed patch z X where
  hired := h.hired
  balance := h.balance
  shop :=
    let s := h.served
    shop _ s.polished.toStocked s.sent.fluent.aboard.pad s.sent.laws s.on_.bond
  curfew := curfew h.fits.window

variable [Teller.AngleLaw]

lemma Qualified.activated (h : Qualified patch z X) :
    Activated patch z X :=
  ⟨h.billed,h.fits,h.served,h.sends⟩

end

variable [Period.TillKit] [Teller.DepositLaw]
  [WagesLaw] [HarborCore] [OpenWater]
  [CastLaw] [CandorLaw] [ReliefAPI] [PayrollLaw]
  [Teller.Deposit.BillingLaw] [RotationLaw] [Teller.AngleLaw]

theorem activation :
    ActLaw where
  activate := Qualified.activated

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
