module

public import OAI.NumberTheory.Langlands.LatticeModifications.Price

/-!
# Localizing horizontal masks

For a stationary Era KH mask, it suffices to own the horizontal cuts through
the relatively compact patch under study. To that end we may crop a global
mirror recipe to this patch before descending via Tide.

Here a patch is either the whole space or a mask; the latter need not be
positive-measure. We use raw masks (no quotient by a.e.-equality). Every
crop pays for the area inside the patch only.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

variable {F : Type} [Field F] [NumberField F]

abbrev Patch (S : FieldSetup F) := Option (Mask S)

namespace Patch

variable {S : FieldSetup F} (C : Patch S)

/-- Restrict to the patch. -/
def crop (Ω : Mask S) : Mask S :=
  match C with
  | none => Ω
  | some U => U ⊓ Ω

def Allows (Ω : Mask S) : Prop := C.crop Ω = Ω

def area (Ω : Mask S) : ℝ :=
  (Offset.Haar S.n F S.b).real (C.crop Ω)

theorem crop_le (Ω : Mask S) : C.crop Ω ≤ Ω := by
  cases C <;> simp [crop]

theorem crop_inf (a b : Mask S) : C.crop (a ⊓ b) = C.crop a ⊓ C.crop b := by
  cases C with
  | none => rfl
  | some _ =>
    simp only [crop]
    rw [inf_assoc, inf_left_comm a]
    simp

theorem allows (Ω : Mask S) : C.Allows (C.crop Ω) := by
  cases C <;> simp [Allows, crop]


theorem crop_sup (a b : Mask S) : C.crop (a ⊔ b) = C.crop a ⊔ C.crop b := by
  cases C with
  | none => rfl
  | some _ => simp only [crop, inf_sup_left]

theorem crop_bot : C.crop ⊥ = ⊥ := bot_unique (C.crop_le _)

theorem crop_mono : Monotone C.crop := fun _ _ h =>
  inf_eq_left.mp <| (C.crop_inf ..).symm.trans <| congrArg _ <| inf_eq_left.mpr h

theorem allows_none (Ω : Mask S) : Allows none Ω := rfl

theorem allows_some {U Ω : Mask S} : Allows (some U) Ω ↔ Ω ≤ U := inf_eq_right

theorem Allows.mono {C : Patch S} {a b : Mask S} (h : C.Allows b) (le : a ≤ b) :
    C.Allows a := by
  cases C with
  | none => exact allows_none _
  | some _ => exact allows_some.mpr (le.trans (allows_some.mp h))

theorem Allows.area {C : Patch S} {Ω : Mask S} (h : C.Allows Ω) :
    C.area Ω = (Offset.Haar S.n F S.b).real Ω :=
  congrArg (fun a : Mask S => (Offset.Haar S.n F S.b).real a) h

theorem area_nonneg (Ω : Mask S) : 0 ≤ C.area Ω :=
  MeasureTheory.measureReal_nonneg

end Patch
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
