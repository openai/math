module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Ages
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Ripple

/-!
# Chargeability through a single Legend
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

open OZero

/-- Awaiting valid years. -/
def Forecast : Prop :=
  ∀ᶠ i in U.f, ∀ A, v.ok i A → ∃ t, (Terrain.land v.a.T t v.a.z).Valid (v.year i) A

/-- Criterion through unary Legend. -/
def Lasts (r : v.Fee) : Prop :=
  ∀ᶠ i in U.f, ∀ A, v.ok i A →
    Reframable (v.year i) v.a.T A (mask v r A) ∧
    Ripple (v.year i) D v.a.T v.fuel.gears (fun j => A.withZoom (v.a.z j)) (mask v r A)

variable {v}

lemma chargeable (auth : v.Authorized) {r : v.Fee} (lasts : Lasts v r)
    {h : ℝ} (hr : v.Bounded h r) :
    Chargeable v (mask v r) := by
  obtain ⟨d,ready⟩ := auth.exists_ready hr
  filter_upwards [lasts, auth.rolls hr ready] with i price rolls A ok
  let H := h + v.W
  have cap : ∀ j x, mask v r A j x ≤ H :=
    fun _ _ => (hr.2.2 _).trans (le_add_of_nonneg_right auth.pos.le)
  have wide : ∀ᶠ j in (v.year i).f, H ≤ width v j :=
    rolls.2.mono fun _ k => k.1.wide
  refine ⟨⟨H,add_pos_of_nonneg_of_pos hr.1 auth.pos,?_⟩,(price A ok).1,?_⟩
  · filter_upwards [wide] with j w
    exact fun x => ⟨(cap j x).trans w,cap j x⟩
  · refine ⟨d (v.year i) A,(price A ok).2 (wide.mono fun j w => ⟨w,cap j⟩) ?_⟩
    exact (rolls.1 A ok).genuine

lemma zero_bound (h : ℝ) (hp : 0 ≤ h) : v.Bounded h 0 :=
  ⟨hp,le_refl _, fun _ => hp⟩

lemma venueReady (auth : v.Authorized) (hw : Forecast v) : VenueReady v := by
  obtain ⟨d,ready⟩ := auth.exists_ready (zero_bound 0 le_rfl)
  filter_upwards [hw,auth.rolls (zero_bound 0 le_rfl) ready] with i weather rolls A ok
  refine ⟨?_,weather A ok⟩
  filter_upwards [rolls.2] with j back
  exact auth.pos.trans_le ((zero_add _).symm.trans_le back.1.wide)

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
