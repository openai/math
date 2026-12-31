module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Payroll
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Late
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.ULaw

/-!
# Approval at the unary till

The Persona passbook and the Mandate one coincide by construction.
In particular:

* `Persona.Late` pays announced salary by late billing at this till.
* For direct billing, the LHSs of `Signed.invoice` and `Signed.slip`
  also use charges from this passbook.
* Unary approval for this till is available from enrollment.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open CategoryTheory.Langlands
open Lander Author Mandate
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U}
variable (a : Persona b y)

variable (H : Head a.site) (d : Bool) (X : H.D.Rig)

theorem till_eq : (a.photo H d).till X = a.cab.till H d X := rfl

section
variable [Serre.Available.{0}]

theorem register_eq : a.register H d X =
    Teller.Deposit.passbook (x := b.run.years) (p := b.run.wide)
      (a.cab.till H d X).deposit := rfl

theorem wage_eq (n : Seal.Mode) :
    (a.bounty H d n).wage X = (a.register H d X).issue n := rfl

end

variable [LocalCore C] [SemTensor C] [TailTensor C]
  {a}

lemma Listed.approved [Wall.Bunker.EstateAPI l.ground]
    {c : Census} (h : a.Listed (c.emblem l))
    {H : Head a.site} (good : H.Good c) : a.year.Approved H (c.emblem l) :=
  ⟨h.current, h.ci, fun d => ⟨_, _, h.ages d, rfl⟩, h.enlisted.folio, good.lit h.good⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
