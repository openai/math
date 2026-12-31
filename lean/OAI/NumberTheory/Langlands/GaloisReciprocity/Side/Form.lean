module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape
public import OAI.NumberTheory.Langlands.Profile.Zoom
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Viewing a profile from the other side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.MeasureTheory TimeGroup
open scoped NNReal

namespace Side

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [BorelSpace G]

/-- Sent to the deck on side s: identity on the low side, weighted inversion on the high. -/
def form : Side → Profile G → Profile G
  | low, f => f
  | high, f => f.dual

variable (s : Side) (f g : Profile G)

@[simp] theorem form_low : low.form f = f := rfl

theorem form_high : high.form f = f.dual := rfl

@[simp] theorem form_form : s.form (s.form f) = f := by cases s <;> simp [form_high]

@[simp] theorem form_zero : s.form (0 : Profile G) = 0 := by cases s <;> simp [form_high]

@[simp] theorem form_add : s.form (f + g) = s.form f + s.form g := by
  cases s <;> simp [form_high]

@[simp] theorem form_sub : s.form (f - g) = s.form f - s.form g := by
  cases s <;> simp [form_high]

@[simp] theorem form_sup : s.form (f ⊔ g) = s.form f ⊔ s.form g := by
  cases s <;> simp [form_high]

@[simp] theorem form_inf : s.form (f ⊓ g) = s.form f ⊓ s.form g := by
  cases s <;> simp [form_high]

@[simp] theorem form_smul (c : ℝ≥0) : s.form (c • f) = c • s.form f := by
  cases s <;> simp [form_high]

variable [CompactSpace G]

@[simp] theorem mass_form : (s.form f).mass = s.mass f := by cases s <;> simp [form_high]

@[simp] theorem moment_form : (s.form f).moment = s.flip.mass f := by
  cases s <;> simp [form_high]

theorem jordan_form (hf : f.Jordan) : (s.form f).Jordan := by
  cases s
  · exact hf
  · exact hf.dual

private theorem form_ae_mono (h : f ≤ᵐ[kappa G] g) : s.form f ≤ᵐ[kappa G] s.form g := by
  rw [← Profile.mass_sub_eq_zero_iff, ← form_sub, mass_form]
  cases s
  · exact (Profile.mass_sub_eq_zero_iff f g).mpr h
  · rw [mass_high, Profile.moment_eq_mass_weight, Profile.mass_eq_zero_iff]
    filter_upwards [h] with z hz
    simp [Profile.sub_apply, sub_nonpos.mpr hz]

theorem form_ae_le : s.form f ≤ᵐ[kappa G] s.form g ↔ f ≤ᵐ[kappa G] g :=
  ⟨fun h ↦ by simpa using form_ae_mono s _ _ h, form_ae_mono s _ _⟩

theorem form_ae_eq : s.form f =ᵐ[kappa G] s.form g ↔ f =ᵐ[kappa G] g := by
  constructor
  · intro h
    exact ((form_ae_le ..).mp h.le).antisymm ((form_ae_le ..).mp h.ge)
  · intro h
    exact ((form_ae_le ..).mpr h.le).antisymm ((form_ae_le ..).mpr h.ge)

end Side
end OAI.NumberTheory.Langlands.GaloisReciprocity
