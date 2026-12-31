module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge

/-!
# Raw coupon price on the physical prefixes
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

abbrev matter (d : v.Copy) (j : I) (b : Tokens) :=
  d (v.year j) b.pay j

/-- Year paper clipped to native, then prefix width v.W. -/
abbrev focus (d : v.Copy) (j : I) (b : Tokens) (w : v.W ≤ (v.gear j).c.W) :=
  (up (D.parcel S (b.pay.withZoom (v.a.z j))) w).pull
    (matter v d j b ⊓ native v.k b.pay j)

/-- Raw coupon gap amount, after scalar reduction, on any
legitimate seen backed token and at any accurately numbered marker:
exactly the gap (other orientation) of wage pages in physical prefix.
Normalization by positive word unit on the right. -/
def Price : Prop :=
  ∀ {i j h} {b : Tokens} {m} (d₁ d₂ : v.Copy), v.Backed i j h → v.Seen j b →
    v.Numbered j b.pay m →
    ∀ {q} (u : (v.a.lamps j).Shade q), u.Sound →
      ∀ (w : v.W ≤ (v.gear j).c.W),
        (v.a.lamps j).gap
          ((u.reduce (v.machine.V j b)).push ((v.raw d₁).cut j b))
          ((u.reduce (v.machine.V j b)).push ((v.raw d₂).cut j b)) /
            (v.s₀.s j).unit m =
        gap (focus v d₂ j b w) (focus v d₁ j b w) / (v.W * v.dA b.pay j)

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
