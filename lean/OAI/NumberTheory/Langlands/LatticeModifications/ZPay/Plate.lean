module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Paint
import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Light
import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Beam
import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Chute

/-!
# Coupon price proof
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

omit [GenericKit] in
private lemma score_eq {B : Bench} {p q : PIT.Lamp B} (u : p.Shade q)
    {X Y} {A A' : p.Cut X} {D D' : p.Cut Y}
    (h : Sync p.Cut A D) (k : Sync p.Cut A' D') :
    p.gap ((u.reduce X).push A) ((u.reduce X).push A') =
    p.gap ((u.reduce Y).push D) ((u.reduce Y).push D') := by
  cases h
  rw [k.eq]

omit [GenericKit] in
private lemma divide (f g w d : ℝ) (p : 0 < f) :
    f * g / w / (f * d) = g / (w * d) := by
  rw [div_div, mul_left_comm w f, mul_div_mul_left _ _ p.ne']

theorem price : Price v := by
  intro i j h b m d₁ d₂ bk seen num q u sound w
  rw [score_eq u (raw_seen v seen d₁) (raw_seen v seen d₂),
    reduced_shown_gap bk.sleeve.valid bk.sleeve.alpha bk.sal sound, bk.width]
  obtain ⟨ep,ker⟩ := chute_good v bk seen
  have money := dispatch_gap _ ep ker w (matter v d₁ j b) (matter v d₂ j b)
  refine (congrArg₂ (fun g z : ℝ => g / v.W / z) money num).trans ?_
  exact divide _ _ _ _ ((v.k j).stamp b.pay).pos

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
