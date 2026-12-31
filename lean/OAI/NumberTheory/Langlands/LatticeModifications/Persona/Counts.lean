module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Late
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Clerk

/-!
# Fee readings at resized venues

Both predicates are equalities against the posed fee.
For one script we score against issue directly;
for an invoice the comparison works with any ticket.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona
open Lander Author Mandate BoxOffice
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}
  [Serre.Available.{0}]
open Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
variable (a : Persona b y) (H : Head a.site) (d : Bool)
  (X : H.D.Rig) (r : b.run.years.Layouts)

abbrev cashDesk := ((b.run.years.resize r).scene U (a.site.side d) a.m).sec .direct

abbrev receiptBook := ((a.photo H d).salaryDeposit r X).passbook

def Counts (p : Peak.Invoice (H.counter d X).dir)
    (fee : (a.cashDesk d r).C.Obj → ℂ) : Prop :=
  ∀ ⦃θ⦄,
    ((b.run.years.resize r).scene U (a.site.side d) a.m).Ticket .direct
      (a.receiptBook H d X r).till.home
      (H.counter d X).dir.old (a.receiptBook H d X r).seed 1 θ →
    ∀ Z,
      (a.receiptBook H d X r).till.home.late (orthant _) (H.counter d X).dir.old
        (fun Y => p.read (fun s => (a.receiptBook H d X r).till.register.pay s Y))
        (θ.h.obj Z) = fee Z

def CountsSlip (s : (H.counter d X).desk.Script)
    (fee : (a.cashDesk d r).C.Obj → ℂ) : Prop :=
  (a.receiptBook H d X r).issue .direct s = fee

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
