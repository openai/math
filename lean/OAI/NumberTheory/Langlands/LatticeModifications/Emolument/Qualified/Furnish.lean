module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Qualified.Hire
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI

/-!
# Registration at a qualified shutter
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

variable [LocalCore C] [SemTensor C] [TailTensor C]
  {patch : Legend.Patch l} {z : a.Photo} {X : z.B.A.Rig}

namespace Qualified
variable (h : Qualified patch z X)
include h

lemma registered :
    b.run.Registered (z.till X) (fun _ => S.clock.totalDim) :=
  h.enlisted.folio.registered h.session h.ok h.ci ⟨a.d, h.enlisted.age_at h.admitted⟩ rfl

variable [Period.TillKit]

lemma fits :
    (z.deposit X).Fits b.run.buttons (fun _ => S.clock.totalDim) :=
  h.registered.fits

omit [Period.TillKit] in
lemma light : z.g.light (fun _ => S.clock.totalDim) = S.clock.totalDim := by
  rw [Face.light, h.admitted.active.slots, Finset.sum_singleton]

variable [Serre.Available.{0}]

lemma served [Teller.DepositLaw] :
    (z.deposit X).Served S.clock.totalDim :=
  h.light ▸ h.fits.served

lemma sends [Teller.AngleLaw] :
    (z.deposit X).Sends S.clock.totalDim :=
  h.light ▸ h.fits.sends

end Qualified
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
