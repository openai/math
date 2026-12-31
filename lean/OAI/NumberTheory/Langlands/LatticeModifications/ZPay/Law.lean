module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Joint
import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Cross
import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.PayStack
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Delivery

/-!
# Printer law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open scoped Ac

open Emolument Supply Custodian Lander Filter

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable (v : Vigil x U y)

private lemma issued (hv : v.Authorized) {h u d} (hd : Print v h u d) (hp : 0 ≤ h) :
    Issued v h d := by
  have zero : v.Bounded h 0 := ⟨hp, le_refl _, fun _ => hp⟩
  obtain ⟨_,ready⟩ := hv.exists_ready zero
  filter_upwards [hd, hv.rolls zero ready] with i pages roll
  filter_upwards [roll.2] with j good
  have bk := good.1
  have del (A) (ok : v.ok i A) : v.Delivered j A (d (v.year i) A) h :=
    bk.deliver ok (pages A ok).2.1 ((pages A ok).2.2 j)
  exact ⟨bk, del, fun b seen => bk.paid seen (del _ (bk.bands seen.enrolled))⟩

theorem printer (hv : v.Authorized) : Printer v where
  mono g e := g.mono e
  issued := issued v hv
  stack h u d pos hprint := by
    have joint := print_stack u d hprint
    exact ⟨joint, crossed_of_issued v d
      (fun a => issued v hv (hprint a) pos) (issued v hv joint pos)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
