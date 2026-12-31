module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Release
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert

/-!
# Lower raw slot service interface

The condition on the width lets us absorb tolls and fixed depth
shifts as we take longer depths. The reserve condition is only on
one chip.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MGL Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}

variable [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable {K : LabelKit} {R : RateAtlas K}

def SlotRights (l : S.Scope p) (U : UFrame I) (D : ∀ i, Vox R p (C i)) (q : Gears)
    (shape : S.QuakeShape) (B : ℝ) (n : ℕ)
    (Ω : AutoSpace S.n F → Set (Offset S.n F)) : Prop :=
  ∀ {y} (r : Station I l y) (A : Badges) (k : ℕ) (f : Badge) (P : Reserve)
    (v : Viewport U),
    y k = shape → A.slots = {k} → r.Valid U A → r.Fast U A k f →
      ‖r.s0.color f.col‖ < B →
      (∃ j, P f j = true) →
      (∃ δ > (0:ℝ), ∀ᶠ i in U.f, δ ≤ v.width i) →
      r.Release A k f (r.capsule D q P A) v n Ω

end OAI.NumberTheory.Langlands.LatticeModifications

