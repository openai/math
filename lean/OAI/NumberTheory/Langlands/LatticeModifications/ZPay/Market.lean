module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Ages
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Spot

/-!
# Quotation at annual earnings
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
/-- Lift simultaneous wage-desks claims through the actual era. -/
lemma annually (auth : v.Authorized) (P : Badges → I → Prop)
    (h : ∀ᶠ i in U.f, ∀ A, v.ok i A → ∀ᶠ j in (v.year i).f, P A j) :
    ∀ᶠ j in U.f, ∀ A, v.ok j A → P A j := by
  have zero : v.Bounded 0 0 := ⟨le_refl _, le_refl _, fun _ => le_refl _⟩
  obtain ⟨_,ready⟩ := auth.exists_ready zero
  apply v.a.epoch.eventually_iff.mpr
  filter_upwards [auth.rolls zero ready, h] with i roll year
  have yearly : ∀ᶠ j in (v.year i).f,
      ∀ A ∈ (v.a.d.tray i).badges.powerset, v.ok i A → P A j :=
    (eventually_all_finset _).mpr fun A _ => eventually_all.mpr (year A)
  filter_upwards [roll.2,yearly] with j r y A ok
  have bk := r.1.bands ok
  exact y A (Finset.mem_powerset.mpr bk.subset) bk

open OZero ArithmeticIntersections Arith _root_.Topology

variable [HaveSys] {B : Base} {P' : PlaceTower}
  [LengthComplete B.R.G] (f : Festival B P' R)

/-- Market quote through earning era, including uniqueness of the fastest. -/
theorem market (cash : Currency f l y) (hq : v.fuel.gears = f.gears S.chassis)
    (auth : v.Authorized) (hv : VenueReady v) {s} (hs : s ∈ 𝓝 (1 : ℝ)) :
    ∀ᶠ j in U.f, ∀ A, v.ok j A →
      Floats v.fuel.gears f.finiteSpeed v.a.T v.a.z A s j := by
  rw [hq]
  refine annually v auth (fun A j => Floats _ _ _ _ A _ j) ?_
  filter_upwards [hv] with i m A ok
  obtain ⟨_,h⟩ := (m A ok).2
  exact cash.floats h hs

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
