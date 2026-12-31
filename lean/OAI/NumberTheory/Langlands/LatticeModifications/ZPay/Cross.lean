module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Joint
import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Shows
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Year pay crossings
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

/-- Key further property on delivery: transport of the high wage condition. -/
private def Chink (d : v.Copy) (j : I) (b : Tokens) : Prop :=
  (chute v j b).pull (coupon v j b d) = ((v.k j).stamp b.pay).sp (matter v d j b)

private lemma pane {h d} (hd : Issued v h d) :
    ∀ᶠ j in U.f, ∃ i, v.Backed i j h ∧ ∀ b, v.Seen j b → Chink v d j b := by
  apply v.a.epoch.eventually_iff.mpr
  filter_upwards [hd] with i hi
  filter_upwards [hi] with j paid
  refine ⟨i, paid.1, fun b seen => ?_⟩
  change pre v.k b.pay (v.issue b.pay (d (v.year j) b.pay)) j =
    dual v.k b.pay (d (v.year j) b.pay) j
  rw [paid.1.same]
  exact (paid.2.1 _ (paid.1.bands seen.enrolled)).high

lemma crossed_of_issued {α : Type} [Fintype α] {h} (d : α → v.Copy)
    (hd : ∀ a, Issued v h (d a)) (hs : Issued v h (stack v d)) : Crossed v d := by
  filter_upwards [eventually_all.mpr fun a => pane v (hd a), pane v hs] with j a sb b seen
  obtain ⟨i,bk,s⟩ := sb
  apply sync_meet (raw_seen v seen (stack v d)) (fun a => raw_seen v seen (d a))
  rw [← shows_meet bk.sleeve.valid bk.sal]
  congr 1
  apply (chute_good v bk seen).1.pull_injective

  have Each (r : α) : Chink v (d r) j b := by
    obtain ⟨_,_,k⟩ := a r
    exact k b seen
  exact Eq.trans (s b seen)
    (pull_stamp _ Finset.univ (t := fun r => matter v (d r) j b) Each).symm

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
