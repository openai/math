module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Shutter
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Unary
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Margin

/-! # Hiring at qualified shutters -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory.Langlands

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

variable [LocalCore C] [SemTensor C] [TailTensor C]
  {patch : Legend.Patch l} {z : a.Photo} {X : z.B.A.Rig}

namespace Qualified
variable (h : Qualified patch z X)
include h

lemma session : z.Session patch :=
  h.admitted.session h.enlisted.toRange

lemma openTill : (z.till X).Opened :=
  h.enlisted.folio.opened h.session h.ok

lemma ci : U.CI := ⟨_, tendsto_nat_floor_atTop.comp h.enlisted.deep⟩

lemma wages : ∃ dimmer f, a.shooting.Booked f ∧
    a.shooting.Wages b.H patch dimmer f ∧
    a.shooting.Paletted patch f z.g z.legend a.t := by
  obtain ⟨f,n,sub⟩ := h.session.clear
  obtain ⟨dimmer, licenses⟩ := h.enlisted.licenses
  exact ⟨_,_,n.booked,licenses.wages n.booked,
    Shooting.palette_of_fixed n.fits (.of_forall fun _ => rfl)
      h.session.nonempty sub h.session.slots.symm h.session.magic⟩

lemma painted : (watch z).Painted :=
  let ⟨_,_,_,wages,pal⟩ := h.wages
  ⟨_,_,_,wages,pal⟩

lemma priced (c) (w) :
    z.quotePair X c w = yFee z X c (z.B.P.site z.B.q w) :=
  h.admitted.active.run h.ok w _

lemma bounded {r} (v : z.legend.O.Valid r) :
    ∃ L, (watch z).Bounded L r :=
  have g := h.openTill.bank.toGood
  let ⟨b,_,l⟩ := g.sound.bounded v.mem
  ⟨_, le_max_left 0 b, v.nonneg g.debit, fun x => (l x).trans (le_max_right ..)⟩

variable [Period.TillKit]

lemma posts : (z.till X).deposit.Posted :=
  (Period.TillKit.active h.openTill).posted

theorem hired [WagesLaw] : Hired patch z X where
  wages := h.wages
  authorized := WagesLaw.authorized h.painted
  slots := h.session.slots
  quake := h.admitted.active.eq
  price mem c w := by
    have eq (q : l.Quake) (e : q = z.B.q) (v : q.Pair) :
        yFee z X c (z.B.P.site q v) = z.quotePair X c (e ▸ v) := by
      subst q; exact (h.priced c v).symm
    change yFee z X c (z.B.P.loc z.j w) = _
    rw [Province.loc_mem _ _ mem]
    exact eq _ h.admitted.active.eq _
  valid l := (h.posts.toValid.live l le_rfl).valid
  bounded := h.bounded
  ci := h.ci

end Qualified
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
