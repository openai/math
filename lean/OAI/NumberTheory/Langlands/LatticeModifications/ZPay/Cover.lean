module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Start
public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Crossing
import OAI.NumberTheory.Langlands.LatticeModifications.Market

/-!
# All valid fees after Border
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open CategoryTheory.Langlands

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
variable [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {π : Legend.Patch l}

theorem credited_cover (bd : Ingress.Border π v.H)
    {f dimmer} (w : v.a.Wages v.H π dimmer f)
    (p : v.a.Paletted π f v.g v.G v.t)
    (pay : v.Authorized) :
    VenueReady v ∧ ∀ {r}, v.G.O.Valid r → Chargeable v (mask v r) := by
  have op : Ingress.Open π v := Ingress.opened w p
  refine ⟨venueReady pay op.forecast, fun {r} hr => ?_⟩
  obtain ⟨_, _, _, site, _⟩ := p.rigid.exists
  obtain ⟨B,_,hb⟩ := site.honest.sound.bounded hr.mem
  have hr' : v.Bounded (max 0 B) r :=
    ⟨le_max_left .., hr.nonneg site.honest.no_credit,
      fun i => (hb i).trans (le_max_right ..)⟩
  exact chargeable pay (op.lasts bd hr) hr'

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
