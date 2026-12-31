module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Qualified.Furnish

/-!
# Full activation of bill and earnings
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

structure Activated (patch : Legend.Patch l) (z : a.Photo) (X)
    : Prop extends Billed patch z X where
  fits : (z.deposit X).Fits b.run.buttons (fun _ => S.clock.totalDim)
  served : (z.deposit X).Served S.clock.totalDim
  sends : (z.deposit X).Sends S.clock.totalDim

end

class ActLaw : Prop extends RotationLaw where
  activate
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {b : Album x U} {a : b.Snap}
    [Serre.Available.{0}]
    [LocalCore C] [SemTensor C] [TailTensor C]
    {patch : Legend.Patch l} {z : a.Photo} {X : z.B.A.Rig} :
    Qualified patch z X → Activated patch z X

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
