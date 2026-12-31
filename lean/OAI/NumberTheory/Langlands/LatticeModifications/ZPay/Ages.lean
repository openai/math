module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Joint
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Assurance
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Portfolio

/-!
# Wages through the actual years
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

abbrev width := fun j => (v.gear j).c.W

/-- Valid Era desks. -/
def VenueReady : Prop :=
  ∀ᶠ i in U.f, ∀ A, v.ok i A → ValidDesk (v.year i) v.a.T A v.a.z (width v)

/-- Price mask charged through this Era. -/
def Chargeable (u : Mask v) : Prop :=
  ∀ᶠ i in U.f, ∀ A, v.ok i A →
    Credited (v.year i) D v.a.T v.fuel.gears A v.a.z (width v) (u A)

/-- Certification through the Era. -/
def Realized (σ : Sampler D l y) (u : Mask v) : Prop :=
  ∀ᶠ i in U.f, ∀ A, v.ok i A →
    ValidDesk (v.year i) v.a.T A v.a.z (width v) ∧
    Certified (v.year i) v.a.T v.fuel.gears A v.a.z (width v) σ (u A)

variable {v} {σ : Sampler D l y} {u : Mask v}

theorem Chargeable.realized (read : Reader σ) (hv : VenueReady v) (hu : Chargeable v u) :
    Realized v σ u := by
  filter_upwards [hv,hu] with i desk cred A ok
  exact ⟨desk A ok, (cred A ok).certified read (desk A ok)⟩

theorem Chargeable.maximum {α : Type} [Fintype α] (u : α → Mask v)
    (hv : VenueReady v) (hu : ∀ a, Chargeable v (u a)) :
    Chargeable v (maximum v u) := by
  filter_upwards [hv,eventually_all.mpr hu] with i desk cred A ok
  exact Credited.ciSup (fun a => u a A) (desk A ok) (fun a => cred a A ok)

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
